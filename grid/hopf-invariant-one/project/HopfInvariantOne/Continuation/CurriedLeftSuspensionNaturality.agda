{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CurriedLeftSuspensionNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; _⋀∙→refl_; ⋀-fun≡)
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Continuation.CartesianLeftIncidenceFactor as Left

module Strict {ℓ : Level} {S : Pointed ℓ} {T : Type ℓ} (v : typ S → T) where
  Y : Pointed ℓ
  Y = T , v (pt S)
  module On {X Z : Pointed ℓ} (u : X →∙ (Y →∙ Z ∙)) where
    restriction : X →∙ (S →∙ Z ∙)
    restriction .fst x = (λ s → u .fst x .fst (v s)) , u .fst x .snd
    restriction .snd i = (λ s → u .snd i .fst (v s)) , u .snd i .snd
    private
      fast = _⋀∙→refl_ {A = X} {B = S} (idfun (typ X)) v
      straight : (idfun∙ X ⋀→∙ (v , refl)) ≡ fast
      straight = ΣPathP ((funExt (⋀-fun≡ _ _ refl (λ _ → refl)
        (λ x → flipSquare (sym (rUnit (push (inl x)))))
        (λ s → flipSquare (sym (rUnit (push (inr (v s)))))))) , refl)
      square : Smash.uncurry u ∘∙ fast ≡ Smash.uncurry restriction
      square = ΣPathP ((funExt λ
        { (inl tt) → refl
        ; (inr _) → refl
        ; (push (inl _) _) → refl
        ; (push (inr _) _) → refl
        ; (push (push tt _) _) → refl
        }) , sym (rUnit refl))
    uncurry : Smash.uncurry u ∘∙ (idfun∙ X ⋀→∙ (v , refl)) ≡ Smash.uncurry restriction
    uncurry = cong (Smash.uncurry u ∘∙_) straight ∙ square

  module Raised {X Z W : Pointed ℓ} (E : typ Z → pt W ≡ pt W) (zero : E (pt Z) ≡ refl) (u : X →∙ (Y →∙ Z ∙)) where
    private module U = Left.Raise.On E zero
    square : On.restriction (U.up u) ≡ U.up (On.restriction u)
    square = ΣPathP ((funExt λ { north → refl ; south → refl ; (merid _ _) → refl }) , refl)
    natural : Smash.uncurry (U.up u) ∘∙ (idfun∙ (Susp∙ (typ X)) ⋀→∙ (v , refl)) ≡
      Smash.uncurry (U.up (On.restriction u))
    natural = On.uncurry (U.up u) ∙ cong (Smash.uncurry {A = Susp∙ (typ X)} {B = S} {C = W}) square

module At {ℓ : Level} {X Z W S Y : Pointed ℓ} (E : typ Z → pt W ≡ pt W) (zero : E (pt Z) ≡ refl) where
  private module U = Left.Raise.On E zero
  module Along (v : S →∙ Y) (u : X →∙ (Y →∙ Z ∙)) where
    restricted = Iso.inv (Smash.adjunctionIso X S Z) (Smash.uncurry u ∘∙ (idfun∙ X ⋀→∙ v))
  natural : (v : S →∙ Y) (u : X →∙ (Y →∙ Z ∙)) → Smash.uncurry (U.up u) ∘∙ (idfun∙ (Susp∙ (typ X)) ⋀→∙ v) ≡
    Smash.uncurry (U.up (Along.restricted v u))
  natural = →∙J (λ y v → (u : X →∙ ((typ Y , y) →∙ Z ∙)) →
    Smash.uncurry (U.up u) ∘∙ (idfun∙ (Susp∙ (typ X)) ⋀→∙ v) ≡
    Smash.uncurry (U.up (Iso.inv (Smash.adjunctionIso X S Z) (Smash.uncurry u ∘∙ (idfun∙ X ⋀→∙ v)))))
    (λ v u → Strict.Raised.natural v E zero u ∙ cong (λ k → Smash.uncurry {A = Susp∙ (typ X)} {B = S} {C = W} (U.up k))
      (sym (Iso.ret (Smash.adjunctionIso X S Z) (Strict.On.restriction v u))
        ∙ cong (Iso.inv (Smash.adjunctionIso X S Z)) (sym (Strict.On.uncurry v u))))
