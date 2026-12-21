{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenLiftChoice where

-- The fibre of stabilization over the marked binary generator d
-- has four points. Its η-readings record one bit and a complement
-- of the distinguished line in π₁₂(S³).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using
  (_≃_; isEquiv; isPropIsEquiv; invEq; secEq; retEq; compEquiv; invEquiv; rCancelIsEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Foundations.HLevels using (isSet×; isSetΣSndProp)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
open import CyclicKernel using (product)
open import CyclicSubgroup using (module Orbit)
open import ThreeByThree using (send; Period)
open import EleventhDescent using (A)
open import ElevenStability using (Stable; stabilize)
open import ElevenLowChoices using (FiveChoice; five-exists; module Higher)
open import ElevenCanonicalTwo using (candidate; d)
open import ElevenComplete using (Root)
open import ElevenToNine using (read)
open import ElevenEtaComparison using (binary)
open import ElevenEtaPlane using (joint)
open import NineDetector using (Choice; two)
open import NinthSelector using (outside-prop)
open import ChosenCharts using (All)
import ElevenFive
import ElevenTwoBound
import StableParity
import NineGeometric
import NineSplitting
import DiagonalCharts
import ChartExtension
open IsGroupHom

private
  module G = GroupStr (snd Stable)
  module P = StableParity.At candidate
  module K = ElevenTwoBound.Small
  module F = Orbit stabilize d (λ x → fst stabilize x ≡ d) (λ _ → G.is-set _ _)
    (λ _ p → p) (λ { (x , p) (a , q) → pres· (snd stabilize) x a ∙ cong₂ G._·_ p q ∙ G.·IdR d })

opaque
  exact : ¬ Period 252 Stable d
  exact p = snotz (cong fst (sym (retEq e (pos 252 ℤ[ ℤGroup/ 8 ]· fone))
    ∙ cong (invEq e) (kerGroup≡ K.scale q ∙ sym (pres1 (snd P.B.chart)))
    ∙ retEq e fzero))
    where
    e : Fin 8 ≃ fst K.group
    e = fst P.B.chart
    q : fst P.embed (pos 252 ℤ[ ℤGroup/ 8 ]· fone) ≡ G.1g
    q = homPresℤ· P.embed fone (pos 252) ∙ cong (pos 252 ℤ[ Stable ]·_) P.B.mark ∙ p

  detects : (a : FiveChoice) → ¬ Period 252 A (fst a)
  detects (x , p) q = exact (subst (Period 252 Stable) p (send {n = 252} stabilize x q))

private
  opaque
    four : T.∥ Fin 4 ≃ FiveChoice ∥₁
    four = T.map (λ a → compEquiv (invEquiv (isoToEquiv (Iso-Fin×Fin-Fin· {2} {2})))
      (compEquiv (fst ElevenFive.kernel) (F.At.action a))) five-exists

Coordinates = Fin 2 × Choice

coordinates : FiveChoice → Coordinates
coordinates (x , p) = fst (fst read x) , binary x (detects (x , p))

private
  setC : isSet Coordinates
  setC = isSet× (GroupStr.is-set (snd (ℤGroup/ 2)))
    (isSetΣSndProp (GroupStr.is-set (snd NineGeometric.A)) outside-prop)

  opaque
    faithful : (a b : FiveChoice) → coordinates a ≡ coordinates b → a ≡ b
    faithful (x , p) (y , q) h = Σ≡Prop (λ _ → G.is-set _ _)
      (joint x y (p ∙ sym q) (cong (fst (fst NineSplitting.stable))
        (≡-× (cong fst h) (cong (λ u → fst (snd u)) h))))

    complete : isEquiv coordinates
    complete = T.rec2 (isPropIsEquiv _) (λ e k →
      rCancelIsEquiv coordinates (fst e)
        (finite-equivalence setC (product (fin-bound 2) (equivalence-bound k (fin-bound 2)))
          (λ i → coordinates (fst e i)) (λ {i} {j} p → sym (retEq e i)
            ∙ cong (invEq e) (faithful (fst e i) (fst e j) p) ∙ retEq e j))
        (snd e)) four two

equivalence : FiveChoice ≃ Coordinates
equivalence = coordinates , complete

-- Selecting the zero bit leaves exactly the ninth-stem choice.
normalized : Choice → FiveChoice
normalized c = invEq equivalence (fzero , c)

opaque
  mark : (c : Choice) → coordinates (normalized c) ≡ (fzero , c)
  mark c = secEq equivalence (fzero , c)

  reading : (c : Choice) → fst read (fst (normalized c)) ≡ (fzero , fst c)
  reading c = cong (λ z → fst z , fst (snd z)) (mark c)

  unique : (c : Choice) (a : FiveChoice) → coordinates a ≡ (fzero , c) → a ≡ normalized c
  unique c a p = faithful a (normalized c) (p ∙ sym (mark c))

-- Keep the prescribed marks throughout the earlier diagrams. No
-- further search through either S⁵ chart is needed.
module With (c : Choice) (w : Root) where
  private module Ten = DiagonalCharts.FromChoice.Tenth c
  module H = Higher w (normalized c)
  open ChartExtension.Assemble c w (normalized c)
    record { fifteen-five = Ten.fifteen-five ; sixteen-five = H.five }
    Ten.sixteen-six public hiding (module Higher)

charts : Choice → Root → All
charts = With.charts
