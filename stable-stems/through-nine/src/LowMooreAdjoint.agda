{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LowMooreAdjoint where

-- Adjunction on classes. The suspension used here is the straight
-- suspension of the underlying map, pointed at the north pole.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; ΩSuspAdjointIso)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Puppe using (Maps)

S : Pointed₀ → Pointed₀
S X = Susp∙ (typ X)

s : {X Y : Pointed₀} → (X →∙ Y) → (S X →∙ S Y)
s f = suspFun∙ (fst f)

module _ {X Y : Pointed₀} where
  up : (X →∙ Ω Y) → (S X →∙ Y)
  up = Iso.fun ΩSuspAdjointIso

  down : (S X →∙ Y) → (X →∙ Ω Y)
  down = Iso.inv ΩSuspAdjointIso

  cancel : (f : S X →∙ Y) → up (down f) ≡ f
  cancel = Iso.sec ΩSuspAdjointIso

module _ {X Y : Pointed₀} where
  natural : {W : Pointed₀} (f : X →∙ Ω Y) (g : W →∙ X) → up (f ∘∙ g) ≡ up f ∘∙ s g
  natural f g = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)

  up-zero : up (const∙ X (Ω Y)) ≡ const∙ (S X) Y
  up-zero = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

abstract
  lower-null : {X W Y : Pointed₀} (f : S X →∙ Y) (g : W →∙ X) →
    ∣ f ∘∙ s g ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ down f ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂
  lower-null f g p =
    sym (cong ∣_∣₂ (Iso.ret ΩSuspAdjointIso (down f ∘∙ g)))
    ∙ cong (ST.map down) (cong ∣_∣₂ (natural (down f) g ∙ cong (_∘∙ s g) (cancel f))
      ∙ p ∙ sym (cong ∣_∣₂ up-zero))
    ∙ cong ∣_∣₂ (Iso.ret ΩSuspAdjointIso _)

  composition : {X Y Z : Pointed₀} (f : Y →∙ Z) (g : X →∙ Y) →
    s (f ∘∙ g) ≡ s f ∘∙ s g
  composition f g = ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , rUnit refl)

module _ {X Y : Pointed₀} where
  abstract
    double-natural : {W : Pointed₀} (f : X →∙ Ω (Ω Y)) (g : W →∙ X) →
      up (up (f ∘∙ g)) ≡ up (up f) ∘∙ s (s g)
    double-natural f g = cong up (natural f g) ∙ natural (up f) (s g)

    same : (f : S (S X) →∙ Y) → up (up (down (down f))) ≡ f
    same f = cong up (cancel (down f)) ∙ cancel f

    zero : up (up (const∙ X (Ω (Ω Y)))) ≡ const∙ (S (S X)) Y
    zero = cong up up-zero ∙ up-zero

    reflect : (f : X →∙ Ω (Ω Y)) →
      ∣ up (up f) ∣₂ ≡ ∣ const∙ (S (S X)) Y ∣₂ → ∣ f ∣₂ ≡ ∣ const∙ X (Ω (Ω Y)) ∣₂
    reflect f p = sym (cong ∣_∣₂ (round f)) ∙ cong (ST.map (λ g → down (down g)))
      (p ∙ sym (cong ∣_∣₂ zero)) ∙ cong ∣_∣₂ (round _)
      where
      round : (h : X →∙ Ω (Ω Y)) → down (down (up (up h))) ≡ h
      round h = cong down (Iso.ret ΩSuspAdjointIso (up h)) ∙ Iso.ret ΩSuspAdjointIso h

module _ {X Y : Pointed₀} where
  abstract
    null : (f : S (S X) →∙ Y) {W : Pointed₀} (g : W →∙ X) →
      ∣ f ∘∙ s (s g) ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ down (down f) ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂
    null f g p = reflect (down (down f) ∘∙ g)
      (cong ∣_∣₂ (double-natural (down (down f)) g ∙ cong (_∘∙ s (s g)) (same f)) ∙ p)

    lift-null : (f : S (S X) →∙ Y) {W : Pointed₀} (g : W →∙ X) →
      ∣ down (down f) ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ f ∘∙ s (s g) ∣₂ ≡ ∣ const∙ _ _ ∣₂
    lift-null f g p =
      sym (cong ∣_∣₂ (double-natural (down (down f)) g ∙ cong (_∘∙ s (s g)) (same f)))
      ∙ cong (ST.map (λ h → up (up h))) p ∙ cong ∣_∣₂ zero
