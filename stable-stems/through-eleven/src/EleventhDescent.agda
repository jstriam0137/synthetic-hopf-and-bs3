{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EleventhDescent where

-- The marked C₃ kernel in stem ten makes the next James boundary
-- zero. Thus every class on S⁷ desuspends, and its double desuspends
-- a second time. This gives a lift to S⁵ for every odd-period class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Algebra.Group.Morphisms using (isSurjective; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using
  (isPropIsSurjective; compGroupEquiv; invGroupIso; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fifth-stem)
open import StemSeven.TorsionTransfer using (Inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import SuspensionComposition using (iterate)
open import SevenFibreHopf using (module Adj; module Source)
open import SevenRestriction using (encode; u; letter; one)
open import FibreCohomology using (fibre)
open import SixFibreDetection using (All; detect)
open import MarkedSixth using (sixth-stem)
import JamesCupLift
import SixthFibre
import SixthBoundary
import SixRestriction as R
import FifthRange
import SixColumns
import SixClassification
import SixJames
import SixFibre
import TenthDescent
import TenthComplete

A = π'Gr 15 (S₊∙ 5)
B = π'Gr 16 (S₊∙ 6)
C = π'Gr 17 (S₊∙ 7)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 15
E₆ = suspMapπ'Hom {A = S₊∙ 6} 16
to-seven = iterate 15 4 2

private
  module Cup = JamesCupLift.At 4

  module AtSix (h : Cup.James) (p : Cup.Agreement encode u h) where
    open SixthFibre.On h p using (module F; module G)
    module D = SixthBoundary.On h p
    adj = fst (Source.adj 16)
    project = F.fib→A 16
    include = G.A→B 16

    abstract
      boundary : D.Vanishes
      boundary = transport D.sharp T.∣ TenthComplete.Lower.kernel-chart ∣₁

      square : (x : fst B) → fst E₆ x ≡ Iso.fun adj (fst project (fst include x))
      square = S.elim (λ _ → S.isSetPathImplicit) λ f →
        cong S.∣_∣₂ (bot□ {A = S₊∙ 6} 16 f)
        ∙ cong (Iso.fun adj) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      vanishing : isContr (π' 17 (Ω (S₊∙ 13)))
      vanishing = isOfHLevelRetractFromIso 0 (S.setTruncIso (botᵣIso {A = S₊∙ 12} 17)) (fifth-stem 6)

      onto : isSurjective E₆
      onto x = T.rec T.squash₁ (λ { (v , q) → T.map
        (λ { (w , r) → w , square w ∙ cong (Iso.fun adj) (cong (fst project) r ∙ q) ∙ Iso.sec adj x })
        (G.Ker-B→fib⊂Im-A→B 15 v (boundary v)) })
        (F.Ker-A→B⊂Im-fib→A 16 (Iso.inv adj x) (isContr→isProp vanishing _ _))

  module AtFive (h : SixJames.James) (p : SixJames.Agreement h) where
    module D = SixFibre.On h (fst p)
    module P = SixColumns.On h (SixClassification.On.pulls h p)
    module H = D.F
    module K = D.G
    module L = TenthDescent.Edge {X = S₊∙ 5} h D.j (λ _ → refl) 14
    module Loop = Adj (S₊∙ 5) 15
    Y = π'Gr 15 (Ω (S₊∙ 11))
    module Target = Chart 1 Y (compGroupEquiv (sixth-stem 3)
      (GroupIso→GroupEquiv (invGroupIso (Adj.adj (S₊∙ 10) 15))))

    abstract
      acyclic : All K.fib 15
      acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 15
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          U 16 (FifthRange.On.embedding (fst h) U (P.ten U) (P.fifteen U)))) (pt H.fib)

      small : isContr (π' 15 K.fib)
      small = detect 14 K.fib (isConnectedSubtr 3 6 D.second) acyclic

      even : (x : fst B) → isInIm E₅ (pos 2 ℤ[ B ]· x)
      even x = subst (isInIm E₅)
        (homPresℤ· Loop.up z (pos 2) ∙ cong (pos 2 ℤ[ B ]·_) (Iso.sec (fst Loop.adj) x))
        (L.factor small _ (homPresℤ· (H.A→B 15) z (pos 2) ∙ Target.period _))
        where
        z : π' 16 (Ω (S₊∙ 6))
        z = fst Loop.down x

abstract
  onto-six : isSurjective E₆
  onto-six = T.rec (isPropIsSurjective E₆) (λ { (h , p) → AtSix.onto h p })
    (Cup.extension encode one u letter)

  twice-five : (x : fst B) → isInIm E₅ (pos 2 ℤ[ B ]· x)
  twice-five x = T.rec T.squash₁ (λ { (h , p) → AtFive.even h p x }) SixJames.extension

  twice-seven : (x : fst C) → isInIm to-seven (pos 2 ℤ[ C ]· x)
  twice-seven x = T.rec T.squash₁ (λ { (v , p) → T.map (λ { (w , q) → w ,
    cong (fst E₆) q ∙ homPresℤ· E₆ v (pos 2) ∙ cong (pos 2 ℤ[ C ]·_) p }) (twice-five v) })
    (onto-six x)

  odd : (m : ℕ) → Inverse m 2 → (x : fst C) → pos m ℤ[ C ]· x ≡ 1π' 18 → isInIm to-seven x
  odd m inv x p = T.map (λ { (v , q) → pos (fst inv) ℤ[ A ]· v ,
    homPresℤ· to-seven v (pos (fst inv))
      ∙ cong (pos (fst inv) ℤ[ C ]·_) q ∙ snd inv C x p }) (twice-seven x)
