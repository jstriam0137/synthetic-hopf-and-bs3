{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.RawArrowSquareNaturality where

-- Arbitrary specified squares of raw arrows, with the codomain based at
-- the image of the source point.  The loop comparison uses actual path
-- transport along the supplied square, including its value at that point.
-- Identification with a separately normalized Ω→-square is not implicit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Unit
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid; suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
open import HopfInvariantOne.Geometry.CofiberCounit using (cofiber-map; cofiber-map∙)
open import HopfInvariantOne.Geometry.CofiberFunctor using (cofiber-map-id∙)
import HopfInvariantOne.Geometry.RawCofiberCounitNaturality as Raw

private
  variable
    ℓ : Level

pointed-transport : {X Y : Pointed ℓ} → X ≡ Y → X →∙ Y
pointed-transport {X = X} p = J (λ Y _ → X →∙ Y) (idfun∙ X) p

pointed-transport-refl : (X : Pointed ℓ) → pointed-transport (refl {x = X}) ≡ idfun∙ X
pointed-transport-refl X = JRefl (λ Y _ → X →∙ Y) (idfun∙ X)

family-naturality : {T : Type ℓ} (X Y : T → Pointed ℓ)
  (u : (t : T) → X t →∙ Y t) {s t : T} (p : s ≡ t)
  → pointed-transport (cong Y p) ∘∙ u s
    ≡ u t ∘∙ pointed-transport (cong X p)
family-naturality X Y u {s = s} = J
  (λ t p → pointed-transport (cong Y p) ∘∙ u s
    ≡ u t ∘∙ pointed-transport (cong X p))
  (cong (_∘∙ u s) (pointed-transport-refl (Y s))
    ∙ ∘∙-idʳ (u s) ∙ sym (∘∙-idˡ (u s))
    ∙ cong (u s ∘∙_) (sym (pointed-transport-refl (X s))))

private
  suspension : Pointed ℓ → Pointed ℓ
  suspension X = Susp∙ (typ X)

  suspend-id : (X : Pointed ℓ)
    → suspFun∙ (idfun (typ X)) ≡ idfun∙ (Susp∙ (typ X))
  suspend-id X = ΣPathP
    ((funExt λ { north → refl ; south → refl ; (merid x i) → refl }) , refl)

suspension-transport : {X Y : Pointed ℓ} (p : X ≡ Y)
  → pointed-transport (cong suspension p) ≡ suspFun∙ (pointed-transport p .fst)
suspension-transport {X = X} = J
  (λ Y p → pointed-transport (cong suspension p) ≡ suspFun∙ (pointed-transport p .fst))
  (pointed-transport-refl (suspension X)
    ∙ sym (suspend-id X)
    ∙ cong (λ u → suspFun∙ (u .fst)) (sym (pointed-transport-refl X)))

cofiber-transport : {A B : Type ℓ} (f g : A → B) (p : f ≡ g)
  → pointed-transport (cong cofib∙ p)
    ≡ cofiber-map∙ f g (idfun _) (idfun _) (λ x i → p i x)
cofiber-transport f g p = J
  (λ g p → pointed-transport (cong cofib∙ p)
    ≡ cofiber-map∙ f g (idfun _) (idfun _) (λ x i → p i x))
  (pointed-transport-refl (cofib∙ f) ∙ sym (cofiber-map-id∙ f)) p

module Homotopy (A : Pointed ℓ) {B : Type ℓ} (f g : typ A → B) (p : f ≡ g) where

  private
    loop-cofiber : (typ A → B) → Pointed ℓ
    loop-cofiber h = cofib∙ (Raw.RawArrow.raw-loop A h)

  cofiber-homotopy : cofib∙ f →∙ cofib∙ g
  cofiber-homotopy = cofiber-map∙ f g (idfun _) (idfun _) (λ x i → p i x)

  loop-cofiber-homotopy : loop-cofiber f →∙ loop-cofiber g
  loop-cofiber-homotopy = pointed-transport (cong loop-cofiber p)

  omega-natural : cofiber-homotopy ∘∙ Raw.RawArrow.omega A f
    ≡ Raw.RawArrow.omega A g ∘∙ suspFun∙ (loop-cofiber-homotopy .fst)
  omega-natural =
    cong (_∘∙ Raw.RawArrow.omega A f) (sym (cofiber-transport f g p))
    ∙ family-naturality (λ h → suspension (loop-cofiber h)) cofib∙ (Raw.RawArrow.omega A) p
    ∙ cong (Raw.RawArrow.omega A g ∘∙_) (suspension-transport (cong loop-cofiber p))

private
  suspend-composition : {X Y Z : Pointed ℓ} (f : Y →∙ Z) (g : X →∙ Y)
    → suspFun∙ ((f ∘∙ g) .fst) ≡ suspFun∙ (f .fst) ∘∙ suspFun∙ (g .fst)
  suspend-composition f g = ΣPathP (suspFunComp (f .fst) (g .fst) , rUnit refl)

  paste : {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Pointed ℓ}
    (w₀ : suspension X₀ →∙ Y₀) (w₁ : suspension X₁ →∙ Y₁) (w₂ : suspension X₂ →∙ Y₂)
    (v₀ : Y₀ →∙ Y₁) (v₁ : Y₁ →∙ Y₂) (l₀ : X₀ →∙ X₁) (l₁ : X₁ →∙ X₂)
    → v₀ ∘∙ w₀ ≡ w₁ ∘∙ suspFun∙ (l₀ .fst)
    → v₁ ∘∙ w₁ ≡ w₂ ∘∙ suspFun∙ (l₁ .fst)
    → (v₁ ∘∙ v₀) ∘∙ w₀ ≡ w₂ ∘∙ suspFun∙ ((l₁ ∘∙ l₀) .fst)
  paste w₀ w₁ w₂ v₀ v₁ l₀ l₁ e₀ e₁ =
    ∘∙-assoc v₁ v₀ w₀
    ∙ cong (v₁ ∘∙_) e₀
    ∙ sym (∘∙-assoc v₁ w₁ (suspFun∙ (l₀ .fst)))
    ∙ cong (_∘∙ suspFun∙ (l₀ .fst)) e₁
    ∙ ∘∙-assoc w₂ (suspFun∙ (l₁ .fst)) (suspFun∙ (l₀ .fst))
    ∙ cong (w₂ ∘∙_) (sym (suspend-composition l₁ l₀))

module Square (A : Pointed ℓ) {B C D : Type ℓ}
  (f : typ A → B) (g : C → D) (a : typ A → C) (b : B → D)
  (square : (x : typ A) → b (f x) ≡ g (a x)) where

  private
    module F = Raw.RawArrow A f
    module G = Raw.RawArrow (C , a (pt A)) g
    module Post = Raw.Postcompose A f b
    module H = Homotopy A (b ∘ f) (g ∘ a) (funExt square)
    module Pre = Raw.Precompose A a g

  loop-cofiber-square : cofib∙ F.raw-loop →∙ cofib∙ G.raw-loop
  loop-cofiber-square = Pre.loop-cofiber-pre ∘∙ (H.loop-cofiber-homotopy ∘∙ Post.loop-cofiber-post)

  private
    factored-map : cofib∙ f →∙ cofib∙ g
    factored-map = Pre.cofiber-pre ∘∙ (H.cofiber-homotopy ∘∙ Post.cofiber-post)

    factored-computation : factored-map ≡ cofiber-map∙ f g a b square
    factored-computation = ΣPathP
      ((funExt λ
        { (inl tt) → refl
        ; (inr y) → refl
        ; (push x j) → λ i → cong-∙ (Pre.cofiber-pre .fst)
            (push x) (cong inr (sym (square x))) i j })
        , cong (λ p → cong (Pre.cofiber-pre .fst) p ∙ refl) (sym (rUnit refl))
          ∙ sym (rUnit refl))

    factored-naturality : factored-map ∘∙ F.omega
      ≡ G.omega ∘∙ suspFun∙ (loop-cofiber-square .fst)
    factored-naturality = paste F.omega (Raw.RawArrow.omega A (g ∘ a)) G.omega
      (H.cofiber-homotopy ∘∙ Post.cofiber-post) Pre.cofiber-pre
      (H.loop-cofiber-homotopy ∘∙ Post.loop-cofiber-post) Pre.loop-cofiber-pre
      (paste F.omega (Raw.RawArrow.omega A (b ∘ f)) (Raw.RawArrow.omega A (g ∘ a))
        Post.cofiber-post H.cofiber-homotopy Post.loop-cofiber-post H.loop-cofiber-homotopy
        Post.omega-natural H.omega-natural)
      Pre.omega-natural

  omega-natural : cofiber-map∙ f g a b square ∘∙ F.omega
    ≡ G.omega ∘∙ suspFun∙ (loop-cofiber-square .fst)
  omega-natural = cong (_∘∙ F.omega) (sym factored-computation) ∙ factored-naturality
