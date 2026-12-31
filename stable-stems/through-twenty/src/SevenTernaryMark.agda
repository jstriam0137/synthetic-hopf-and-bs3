{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenTernaryMark where

-- The 3-primary projection of ⟨β₁(7), 3, α₁(17)⟩ in π₂₁(S⁷)
-- is a singleton. The same test that proves the stable upper bound
-- detects its nonzero value before stabilization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ThreeByThree using (Period)
open import SevenRestriction using (encode; u; one; letter)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HopfLiftDesuspension using (suspend-composite-at)
open import FourteenthSixDescent using (A₇; E₆)
open import FourteenthTernaryBracket using (KillsSix; ReadsSeven; module At)
open import SevenThirdChart using (Odd; module T₇)
open import BetaOne as B using (α₁)
import StemSeven.EtaPre as Pre
import StemSeven.ThirdChart as Third
import FourteenFifthBounds
import JamesCupLift
import SixthMooreClass
import SevenThirdWitness
import SevenThirdChart
import EleventhDescent as E
import BetaSeven
import HigherStems.Toda as Toda
import TodaClassReading
open IsGroupHom
open S using (∣_∣₂)

private
  module A = GroupStr (snd A₇)
  module Cup = JamesCupLift.At 4
  module C = SevenThirdChart.At FourteenFifthBounds.nine
  r = Torsion.scale A₇ (π'-comm 19 {A = S₊∙ 7}) 64
  g = degree 16 3
  h = α₁ 12
  pre = Pre.With.At.by h (S₊∙ 7)

  abstract
    kills : KillsSix r
    kills x = sym (homPresℤ· E₆ x (pos 64)) ∙ C.misses _
      (cong (pos 3 ℤ[ A₇ ]·_) (homPresℤ· E₆ x (pos 64)) ∙ C.period _)

    left : (v : fst E.C) → isInKer r (fst pre v)
    left v = T.rec (S.squash₂ _ _) (λ { (z , t) → cong (fst r)
      (cong (fst pre) (sym t) ∙ sym (exchange z)) ∙ kills _ }) (E.onto-six v)
      where
      exchange : (z : fst E.B) →
        fst E₆ (S.map (_∘∙ h) z) ≡ fst pre (fst E.E₆ z)
      exchange = S.elim (λ _ → S.isSetPathImplicit) λ a →
        cong ∣_∣₂ (suspend-composite-at 16 19 a h)

    right : (f : S₊∙ 17 →∙ S₊∙ 7) → ∣ f ∣₂ ≡ BetaSeven.β₁ →
      (v : π' 21 (S₊∙ 17)) → isInKer r (fst (π'∘∙Hom 20 f) v)
    right f _ v = cong (fst r) (cong (fst (π'∘∙Hom 20 f))
      (isContr→isProp (fourth-stem 11) v _) ∙ pres1 (snd (π'∘∙Hom 20 f))) ∙ pres1 (snd r)

  module R = TodaClassReading.At BetaSeven.β₁ g h r left right

  abstract
    lifted : T.∥ Σ[ f ∈ (S₊∙ 17 →∙ S₊∙ 7) ] ∣ f ∣₂ ≡ BetaSeven.β₁ ∥₁
    lifted = S.elim {B = λ x → T.∥ Σ[ f ∈ (S₊∙ 17 →∙ S₊∙ 7) ] ∣ f ∣₂ ≡ x ∥₁}
      (λ _ → isProp→isSet T.squash₁) (λ f → T.∣ f , refl ∣₁) BetaSeven.β₁

    null : ∣ g ∘∙ h ∣₂ ≡ 1π' 20
    null = cong (fst (π'∘∙Hom 19 g)) (sym (B.step 11))
      ∙ target-degree (α₁ 11) 3 ∙ cong (pos 3 ℤ[ π'Gr 19 (S₊∙ 17) ]·_) (B.step 11) ∙ B.three 12

    exists : T.∥ R.Witness ∥₁
    exists = T.rec T.squash₁ (λ { (f , p) → T.map (λ c → f , p , c)
      (Toda.Bracket.from-null-classes f g h
        (source-degree 16 3 f ∙ cong (pos 3 ℤ[ π'Gr 16 (S₊∙ 7) ]·_) p ∙ BetaSeven.three) null) }) lifted

value : fst A₇
value = R.value exists

abstract
  reads : (f : S₊∙ 17 →∙ S₊∙ 7) → ∣ f ∣₂ ≡ BetaSeven.β₁ →
    (x : fst A₇) → Toda.Bracket.Member f g h x → value ≡ pos 64 ℤ[ A₇ ]· x
  reads = R.computes exists

  period : Period 3 A₇ value
  period = T.rec (A.is-set _ _) (λ { (f , p , x , t) →
    cong (pos 3 ℤ[ A₇ ]·_) (reads f p x t) ∙ C.period x }) exists

  nonzero : ¬ (value ≡ 1π' 21)
  nonzero z = T.rec Empty.isProp⊥ (λ { (j , p) → T.rec Empty.isProp⊥ (λ { (v , nz) →
    SevenThirdWitness.At.outside j p v nz
      T.∣ 1π' 20 , pres1 (snd E₆) ∙ sym (At.on-seven j p r kills test v) ∣₁ })
      (SixthMooreClass.At.witness j p) }) (Cup.extension encode one u letter)
    where
    test : ReadsSeven r
    test f p x t = sym (reads f p x t) ∙ z

private module Mark = Third.On.Inside A₇ value period nonzero T₇.scale period

chart : GroupEquiv (ℤGroup/ 3) Odd
chart = Mark.chart C.small

at-one : fst (fst (fst chart) (1 , tt)) ≡ value
at-one = Mark.at-one C.small
