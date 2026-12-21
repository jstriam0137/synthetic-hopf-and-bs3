{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenLowChoices where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv using (invEq; secEq; equivEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.Data.Sum as Sum
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; compGroupEquiv; GroupEquiv≡)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.CoprimeSplit using (product)
open import StemSeven.TorsionTransfer using (inverse)
open import ThreeByThree using (Period)
open import SuspensionComposition using (iterate)
open import SevenDescent using (lower)
open import LowClassification using (thirteen-five)
open import PrimaryProjection using (Source)
open import PrimaryImage using (V; primary; E₆)
open import PrimaryCosets using (Lifts; from-five)
open import PrimaryEpsilon using (ε₆)
open import ThirdAxes using (up)
open import ElevenStability using (Stable; stabilize)
open import ElevenIntegral using (Binary; AtTwo; Three; Four; G; H)
open import ElevenCanonicalTwo using (candidate; d)
open import UnstableClient using (quaternionic)
import EighthClassification as Eight
import Epsilon
import EtaSigmaLift
import PrimaryStable
import PrimaryBoundary
import PrimaryCosets
import PrimaryProjection
import ThirdSection
import MuClassification as Mu
import JamesTest
import StemSeven.RimRunJames as Pairs
import ElevenUnstable
import ElevenIntegral as I
import ElevenLowLift
import SevenPrimary
import CubicGenerator
open IsGroupHom using (pres1; pres·; presinv)

-- Although a lift of ησ on S⁶ is not specified, its suspension is
-- unique. Two lifts differ after suspension by at most the image
-- of ε₅, which is detected stably.
private
  module A = GroupStr (snd V)
  module B = GroupStr (snd Source)
  module C = GroupStr (snd (π'Gr 14 (S₊∙ 7)))
  e = fst thirteen-five
  tail = iterate 14 6 3
  post = compGroupHom (π'∘∙Hom 14 PrimaryBoundary.W.w) PrimaryProjection.lower

  abstract
    reflect : (x : fst V) → isInKer lower x → isInIm from-five (fst E₆ x) → isInKer E₆ x
    reflect x p = T.rec (C.is-set _ _) λ { (y , q) → cases (invEq e y)
      (cong (fst from-five) (secEq e y) ∙ q) }
      where
      cases : (i : Fin 2) → fst from-five (fst e i) ≡ fst E₆ x → isInKer E₆ x
      cases (0 , _) q = sym q ∙ cong (fst from-five) (pres1 (snd thirteen-five)) ∙ pres1 (snd from-five)
      cases (1 , _) q = Empty.rec (Epsilon.nonzero (sym PrimaryStable.generator
        ∙ cong (fst tail) q ∙ cong (fst (iterate 16 8 1)) p ∙ pres1 (snd (iterate 16 8 1))))
      cases (2 , ())

    same : (u v : fst V) → Lifts u → Lifts v → fst E₆ u ≡ fst E₆ v
    same u v p q = sym (C.·IdR _) ∙ cong (fst E₆ u C.·_) (sym (C.·InvL _))
      ∙ C.·Assoc _ _ _ ∙ cong (C._· fst E₆ v)
        (sym (cong (fst E₆ u C.·_) (presinv (snd E₆) v))
         ∙ sym (pres· (snd E₆) u (A.inv v)) ∙ vanish) ∙ C.·IdL _
      where
      w : fst V
      w = u A.· A.inv v
      vanish : isInKer E₆ w
      vanish = T.rec (C.is-set _ _) (Sum.rec (λ m → Empty.rec (EtaSigmaLift.obstruction u p m))
        (reflect w (pres· (snd lower) u (A.inv v)
          ∙ cong₂ (GroupStr._·_ (snd (π'Gr 16 (S₊∙ 9)))) (p ∙ sym q) (presinv (snd lower) v)
          ∙ GroupStr.·InvR (snd (π'Gr 16 (S₊∙ 9))) _))) (PrimaryCosets.compare v q u)

  Preimage = Σ[ u ∈ fst V ] Lifts u
  read : T.∥ Preimage ∥₁ → fst Source
  read = T.rec→Set B.is-set (λ a → fst primary (fst a))
    (λ { (u , p) (v , q) → cong (fst post) (same u v p q) })

first second : fst Source
first = fst primary ε₆
second = read PrimaryCosets.exists

abstract
  second-mark : (u : fst V) → Lifts u → second ≡ fst primary u
  second-mark u p = cong read (T.squash₁ PrimaryCosets.exists T.∣ u , p ∣₁)

-- The only parameter for the integral charts on S³ and S⁴ is a
-- two-primary lift of the canonical double. The odd charts use the
-- unique order-three mark and the degree-seven obstruction.
Choice = Σ[ l ∈ fst Source ] Period 8 Source l × (fst up l ≡ pos 2 ℤ[ Stable ]· d)

exists : T.∥ Choice ∥₁
exists = ElevenLowLift.twice candidate

module At (a : Choice) where
  private
    l = fst a
    module J = I.K.Split 3 7 (inverse 3 7 1 2 refl)
    module K = I.K.Split 8 21 (inverse 8 21 5 13 refl)

    forget : GroupHom ThirdSection.A.group Source
    fst forget = fst
    snd forget = makeIsGroupHom (λ _ _ → refl)

    value : fst Binary → fst Source
    value (i , j , k) = (pos (fst i) ℤ[ Source ]· l) B.·
      ((pos (fst j) ℤ[ Source ]· first) B.· (pos (fst k) ℤ[ Source ]· second))

    Marked = Σ[ e ∈ AtTwo ] ((v : fst Binary) → fst (fst (fst e) v) ≡ value v)

    abstract
      unique : isProp Marked
      unique (f , p) (g , q) = Σ≡Prop (λ _ → isPropΠ λ _ → B.is-set _ _)
        (GroupEquiv≡ (equivEq (funExt λ v → kerGroup≡ ThirdSection.A.scale (p v ∙ sym (q v)))))

    module From (c : Mu.Candidate) (u : fst V) (r : Lifts u)
      (h : JamesTest.James) (p : JamesTest.Agreement h) where
      module L = ElevenUnstable.With c u r h p candidate l (fst (snd a)) (snd (snd a))
      marked : Marked
      marked = L.chart , λ { (i , j , k) →
        cong₂ B._·_ (homPresℤ· forget (l , fst (snd a)) (pos (fst i)))
          (cong (λ z → (pos (fst j) ℤ[ Source ]· first) B.· (pos (fst k) ℤ[ Source ]· z))
            (sym (second-mark u r))) }

    canonical : Marked
    canonical = T.rec unique (λ c → T.rec unique (λ { (u , r) → T.rec unique
      (λ { (h , p) → From.marked c u r h p }) Pairs.extension }) PrimaryCosets.exists) Mu.exists

  binary : AtTwo
  binary = fst canonical

  odd : GroupEquiv I.OddFactors (I.K.L.group 21)
  odd = compGroupEquiv (product CubicGenerator.chart SevenPrimary.Three.chart) J.equivalence

  three : GroupEquiv Three G
  three = compGroupEquiv (product binary odd) (compGroupEquiv K.equivalence (I.K.full 168 I.period))

  four : GroupEquiv Four H
  four = compGroupEquiv (product Eight.fifteen-seven three) (quaternionic 13)

-- On S⁵, only the two-primary component needs a lift. On S⁶ the
-- remaining kernel parameter is a half of [ι₆,ι₆]ν₁₁².
import ElevenComplete as Full
import ElevenFive as Five
import SixthSplitting as Six
import EleventhDescent as E
import ElevenStability

FiveChoice = Σ[ a ∈ fst E.A ] fst stabilize a ≡ d

five-exists : T.∥ FiveChoice ∥₁
five-exists = ElevenStability.onto d

module Higher (w : Full.Root) (a : FiveChoice) where
  private module U = GroupStr (snd E.A)
  x : fst E.A
  x = fst a U.· (Full.Three.x w U.· SevenPrimary.Five.element)

  abstract
    mark : fst stabilize x ≡ Full.generator candidate w
    mark = pres· (snd stabilize) (fst a) _
      ∙ cong₂ (GroupStr._·_ (snd Stable)) (snd a)
        (pres· (snd stabilize) (Full.Three.x w) SevenPrimary.Five.element)

  five : GroupEquiv Five.Factors E.A
  five = Five.Marked.chart candidate w (x , mark)

  six : Six.Choice → GroupEquiv Six.Factors E.B
  six b = Six.With.At.chart b candidate w (fst E.E₅ x) mark
