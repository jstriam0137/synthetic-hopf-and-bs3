{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module TripleSmashCupDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.SmashProduct using (_⋀∙_; SmashAdjIso; ⋀→Homogeneous≡)
import Cubical.HITs.Pushout as P
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; isHomogeneousKn)
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.Groups.SphereProduct
open import Cubical.Homotopy.HopfInvariant.Brunerie using (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-abs; Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-⌣)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)

S = S₊∙ 2
Pair = S ⋀∙ S
Triple = S ⋀∙ Pair
unit : S →∙ coHomK-ptd 2
unit = Tr.∣_∣ₕ , refl
private
  pair-cup : S →∙ (S →∙ coHomK-ptd 4 ∙)
  fst pair-cup x = fst (⌣ₖ∙∙ 2 2) (fst unit x) ∘∙ unit
  snd pair-cup = →∙Homogeneous≡ (isHomogeneousKn 4) refl
  inner : Pair →∙ coHomK-ptd 4
  inner = Iso.inv SmashAdjIso pair-cup
  inner-letters : (y z : typ S) → fst inner (P.inr (y , z)) ≡ fst unit y ⌣ₖ fst unit z
  inner-letters y z = cong (λ f → fst (fst f y) z) (Iso.sec SmashAdjIso pair-cup)

  coord = isoToEquiv (SphereSmashIso 2 2)
  restrict : S₊ 2 × S₊ 4 → typ Triple
  restrict (x , t) = P.inr (x , invEq coord t)
  compare : S₊ 2 × S₊ 2 → S₊ 4
  compare p = fst coord (P.inr p)

  leftmost = compGroupIso (Hⁿ-Sⁿ≅Hⁿ-S¹×Sⁿ 3) (×leftSuspensionIso 0 3)
  desuspend-product = GroupIso→GroupHom (invGroupIso leftmost)
  binary = GroupIso→GroupHom (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-abs 1 1)

  hat : S₊ 4 → coHomK 4
  hat = fst inner ∘ invEq coord
  lift-path : fst (GroupIso→GroupHom leftmost) ST.∣ hat ∣₂ ≡
    ST.∣ (λ p → fst unit (fst p) ⌣ₖ hat (snd p)) ∣₂
  lift-path = cong ST.∣_∣₂ (funExt λ { (north , y) → refl ; (south , y) → refl
    ; (merid a i , y) j → Kn→ΩKn+1 5 (step a y j) i })
    where
    step : (a : S¹) (y : S₊ 4) →
      Hⁿ-S¹×Sⁿ→Hⁿ-Sⁿ 3 hat a y ≡ _⌣ₖ_ {n = 1} {m = 4} Tr.∣ a ∣ₕ (hat y)
    step base y = refl
    step (loop i) y = refl

functional : GroupHom (coHomGr 6 (typ Triple)) ℤGroup
functional = compGroupHom (coHomMorph 6 restrict)
  (compGroupHom desuspend-product (compGroupHom (coHomMorph 4 compare) binary))

-- A formula on literal product letters determines a primitive top class.
triple-evaluates-one : (f : typ Triple → coHomK 6) →
  ((x y z : typ S) → f (P.inr (x , P.inr (y , z))) ≡
    fst unit x ⌣ₖ (fst unit y ⌣ₖ fst unit z)) →
  fst functional ST.∣ f ∣₂ ≡ pos 1
triple-evaluates-one f on-letters =
  cong (λ t → fst binary (coHomFun 4 compare (fst desuspend-product t)))
    (cong ST.∣_∣₂ (funExt λ { (x , t) → cong (λ h → h (invEq coord t)) (extend x) }) ∙ sym lift-path)
  ∙ cong (λ t → fst binary (coHomFun 4 compare t)) (Iso.ret (fst leftmost) ST.∣ hat ∣₂)
  ∙ cong (fst binary) (cong ST.∣_∣₂ (funExt λ { (y , z) →
    cong (fst inner) (retEq coord (P.inr (y , z))) ∙ inner-letters y z }))
  ∙ Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ-⌣
  where
  extend : (x : typ S) → (λ t → f (P.inr (x , t))) ≡ (λ t → fst unit x ⌣ₖ fst inner t)
  extend x = ⋀→Homogeneous≡ (λ y → sym (isHomogeneousKn 6 _) ∙ isHomogeneousKn 6 y)
    (λ y z → on-letters x y z ∙ cong (fst unit x ⌣ₖ_) (sym (inner-letters y z)))
