{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveColumnsCoefficient where

-- The James–Hopf map pulls the bottom class back to ±D₂. The mixed
-- coordinate is ±D₁D₂ = ±3D₃. Both signs and the factor three disappear
-- on changing to coefficients killed by two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed; toSusp)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (-ₕDistᵣ)
import Cubical.Cohomology.EilenbergMacLane.Base as H
import ChangeCoefficients as Change
import StemSeven.JamesReading as J
import StemSeven.JamesQuadratic as Q
import StemSeven.LoopPower as L

private
  U = L.L
  j = fst J.read-word
  D₁ : coHom 4 U
  D₁ = S.∣ L.linear ∣₂
  D₂ : coHom 8 U
  D₂ = S.∣ L.quadratic ∣₂
  D₃ : coHom 12 U
  D₃ = S.∣ L.cubic ∣₂

  pull = S.setTruncIso (elim.isIsoPrecompose j 10
    (λ _ → coHomK 8 , Tr.isOfHLevelTrunc 10)
    (isConnectedFunSubtr 10 2 j J.M.read-connected))

  abstract
    back : Iso.fun pull D₂ ≡ S.∣ Q.quadratic₂ ∣₂
    back = cong S.∣_∣₂ (funExt L.quadratic-stage)

    three : D₁ ⌣ D₂ ≡ D₃ +ₕ (D₃ +ₕ D₃)
    three = T.rec (S.squash₂ _ _) (λ r → cong S.∣_∣₂ (funExt r)) L.mixed

  signed : {G B : Group₀} (f : GroupHom G B)
    (kill : (x : fst B) → GroupStr._·_ (snd B) x x ≡ GroupStr.1g (snd B))
    {u v : fst G} → (u ≡ v) ⊎ (u ≡ GroupStr.inv (snd G) v) → fst f u ≡ fst f v
  signed f kill (inl p) = cong (fst f) p
  signed {B = B} f kill {v = v} (inr p) = cong (fst f) p ∙ IsGroupHom.presinv (snd f) v
    ∙ sym (GroupTheory.invUniqueR B (kill (fst f v)))

module On (h : Ω (S₊∙ 5) →∙ Ω (S₊∙ 9))
  (p : h ∘∙ J.read-word ≡ toSuspPointed (S₊∙ 8) ∘∙ J.collapse)
  (u : typ (Ω (S₊∙ 9)) → coHomK 8)
  (letter : (x : S₊ 8) → u (toSusp (S₊∙ 8) x) ≡ Tr.∣ x ∣ₕ) where

  a : coHom 8 U
  a = S.∣ u ∘ fst h ∣₂

  private
    c : coHom 8 (typ J.stage)
    c = S.∣ (λ w → Tr.∣ fst J.collapse w ∣ₕ) ∣₂

    abstract
      stage : Iso.fun pull a ≡ c
      stage = cong S.∣_∣₂ (funExt λ w → cong u (cong (λ f → fst f w) p)
        ∙ letter (fst J.collapse w))

      calibrated : (D₂ ≡ a) ⊎ (D₂ ≡ -ₕ a)
      calibrated = choose Q.collapse-calibration
        where
        choose : (S.∣ Q.quadratic₂ ∣₂ ≡ c) ⊎ (S.∣ Q.quadratic₂ ∣₂ ≡ -ₕ c) →
          (D₂ ≡ a) ⊎ (D₂ ≡ -ₕ a)
        choose (inl r) = inl (isoFunInjective pull D₂ a (back ∙ r ∙ sym stage))
        choose (inr r) = inr (isoFunInjective pull D₂ (-ₕ a) (back ∙ r ∙ cong -ₕ_ (sym stage)))

      cup : (D₁ ⌣ D₂ ≡ D₁ ⌣ a) ⊎ (D₁ ⌣ D₂ ≡ -ₕ (D₁ ⌣ a))
      cup = product calibrated
        where
        product : (D₂ ≡ a) ⊎ (D₂ ≡ -ₕ a) →
          (D₁ ⌣ D₂ ≡ D₁ ⌣ a) ⊎ (D₁ ⌣ D₂ ≡ -ₕ (D₁ ⌣ a))
        product (inl r) = inl (cong (D₁ ⌣_) r)
        product (inr r) = inr (cong (D₁ ⌣_) r ∙ sym (-ₕDistᵣ 4 8 D₁ a))

  module With (A : AbGroup ℓ-zero) (two : (x : fst A) →
    pos 2 ℤ[ AbGroup→Group A ]· x ≡ GroupStr.1g (snd (AbGroup→Group A))) where
    private
      module G = GroupStr (snd (AbGroup→Group (H.coHomGr 12 A U)))
      kill = Change.On.ModTwo.double A 11 two U

    abstract
      eight : (f : coHomK-ptd 8 →∙ EM∙ A 8) →
        fst (Change.On.Map.induced A 7 f U) a ≡ fst (Change.On.Map.induced A 7 f U) D₂
      eight f = sym (signed (Change.On.Map.induced A 7 f U) (Change.On.ModTwo.double A 7 two U) calibrated)

      twelve : (f : coHomK-ptd 12 →∙ EM∙ A 12) →
        fst (Change.On.Map.induced A 11 f U) (D₁ ⌣ a) ≡ fst (Change.On.Map.induced A 11 f U) D₃
      twelve f = sym (signed g kill cup)
        ∙ cong (fst g) three ∙ IsGroupHom.pres· (snd g) D₃ (D₃ +ₕ D₃)
        ∙ cong (fst g D₃ G.·_) (IsGroupHom.pres· (snd g) D₃ D₃ ∙ kill (fst g D₃))
        ∙ G.·IdR _
        where
        g : GroupHom (coHomGr 12 U) (AbGroup→Group (H.coHomGr 12 A U))
        g = Change.On.Map.induced A 11 f U
