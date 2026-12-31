{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopSquareNatural where

-- Looping the pointwise square gives the square on the next loop
-- space. This interchange keeps all degree-two operations compatible
-- with adjunction, even when the source is a Moore space.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘; Ω→∘∙; Ω→pres∙)
open import LowMooreAdjoint using (S; s; down)
open import LoopSquare using (module On)

loop-ext : {X Y : Pointed₀} {f g : X →∙ Ω Y} → ((x : typ X) → fst f x ≡ fst g x) → f ≡ g
loop-ext p = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt p)

module _ {X Y : Pointed₀} where
  abstract
    after : (f : Y →∙ X) → Ω→ f ∘∙ On.square Y ≡ On.square X ∘∙ Ω→ f
    after f = loop-ext λ x → Ω→pres∙ f x x

    unit : (f : S X →∙ Y) → down f ≡ Ω→ f ∘∙ toSuspPointed X
    unit f = loop-ext λ _ → refl

module _ {X Y : Pointed₀} where
  abstract
    lower : {Z : Pointed₀} (f : Y →∙ Z) (g : S X →∙ Y) →
      down (f ∘∙ g) ≡ Ω→ f ∘∙ down g
    lower f g = unit (f ∘∙ g) ∙ cong (_∘∙ toSuspPointed X) (Ω→∘∙ f g)
      ∙ ∘∙-assoc (Ω→ f) (Ω→ g) (toSuspPointed X) ∙ cong (Ω→ f ∘∙_) (sym (unit g))

module At (X : Pointed₀) where
  private
    Y = Ω X
    P : Pointed₀
    P = (typ Y × typ Y) , (refl , refl)
    a b : Y →∙ P
    a = (λ x → x , refl) , refl
    b = (λ x → refl , x) , refl
    m : P →∙ Y
    m = (λ x → fst x ∙ snd x) , sym (rUnit refl)

    first : m ∘∙ a ≡ idfun∙ Y
    first = loop-ext λ x → sym (rUnit x)
    last : m ∘∙ b ≡ idfun∙ Y
    last = loop-ext λ x → sym (lUnit x)

    value : (f : Y →∙ P) → m ∘∙ f ≡ idfun∙ Y → (x : typ (Ω Y)) → fst (Ω→ m) (fst (Ω→ f) x) ≡ x
    value f p x = sym (Ω→∘ m f x) ∙ cong (λ z → fst (Ω→ z) x) p ∙ sym (rUnit x)

    decompose : (x : typ (Ω Y)) → (λ i → x i , x i) ≡ cong (fst a) x ∙ cong (fst b) x
    decompose x j i = (rUnit x ∙ sym (cong-∙ fst (cong (fst a) x) (cong (fst b) x))) j i ,
      (lUnit x ∙ sym (cong-∙ snd (cong (fst a) x) (cong (fst b) x))) j i

  abstract
    interchange : Ω→ (On.square X) ≡ On.square Y
    interchange = loop-ext λ x → cong (fst (Ω→ m)) (decompose x)
      ∙ Ω→pres∙ m (cong (fst a) x) (cong (fst b) x)
      ∙ cong₂ _∙_ (cong (fst (Ω→ m)) (rUnit (cong (fst a) x)) ∙ value a first x)
        (cong (fst (Ω→ m)) (rUnit (cong (fst b) x)) ∙ value b last x)

abstract
  lower-double : {X Y : Pointed₀} (f : S X →∙ Ω Y) →
    down (On.square Y ∘∙ f) ≡ On.square (Ω Y) ∘∙ down f
  lower-double {Y = Y} f = lower (On.square Y) f ∙ cong (_∘∙ down f) (At.interchange Y)
