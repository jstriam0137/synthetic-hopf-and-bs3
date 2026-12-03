{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.SmashStaircase where

-- The finite staircase construction instantiated with the pinned smash
-- bifunctor and actual pointed tower arrows. The grid square is derived
-- from its proved composition laws, rather than supplied as an axiom.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.Staircase as Stair

private variable ℓ : Level

smash-square : {A A' B B' : Pointed ℓ} (f : A →∙ A') (g : B →∙ B')
  → (f ⋀→∙ idfun∙ B') ∘∙ (idfun∙ A ⋀→∙ g)
    ≡ (idfun∙ A' ⋀→∙ g) ∘∙ (f ⋀→∙ idfun∙ B)
smash-square {A = A} {A' = A'} {B = B} {B' = B'} f g =
  sym (⋀→∙-comp (idfun∙ A) f g (idfun∙ B'))
  ∙ cong₂ _⋀→∙_ (∘∙-idˡ f) (∘∙-idʳ g)
  ∙ sym (cong₂ _⋀→∙_ (∘∙-idʳ f) (∘∙-idˡ g))
  ∙ ⋀→∙-comp f (idfun∙ A') (idfun∙ B) g

smashGrid : (F G : ℕ → Pointed ℓ)
  → ((n : ℕ) → F (suc n) →∙ F n)
  → ((n : ℕ) → G (suc n) →∙ G n) → Stair.Grid ℓ
smashGrid F G f g .Stair.Grid.D i j = F i ⋀∙ G j
smashGrid F G f g .Stair.Grid.horizontal i j = f i ⋀→∙ idfun∙ (G j)
smashGrid F G f g .Stair.Grid.vertical i j = idfun∙ (F i) ⋀→∙ g j
smashGrid F G f g .Stair.Grid.square i j = smash-square (f i) (g j)

module Construction (F G : ℕ → Pointed ℓ)
  (f : (n : ℕ) → F (suc n) →∙ F n) (g : (n : ℕ) → G (suc n) →∙ G n) where
  module Staircase = Stair.Construction (smashGrid F G f g)
  open Staircase public using (Stair; first; tail; glue; horizontal; horizontal-first;
    horizontal-tail; step; step-first; step-tail; step-glue; diagonal; layerMap)

  base : diagonal 0 ≡ F 0 ⋀∙ G 0
  base = refl

-- Independent variation under any actual bifunctor supplies the path
-- interchange used on a smash overlap. This also applies to the function
-- on pointed maps above, so the result includes pointedness components.
independent-paths : {X Y Z : Type ℓ} (b : X → Y → Z)
  {x x' : X} {y y' : Y} (p : x ≡ x') (q : y ≡ y')
  → cong (λ z → b z y) p ∙ cong (b x') q
    ≡ cong (b x) q ∙ cong (λ z → b z y') p
independent-paths {X = X} {Y = Y} b {x = x} {y = y} p q =
  J (λ x' p → (y' : Y) (q : y ≡ y')
      → cong (λ z → b z y) p ∙ cong (b x') q
        ≡ cong (b x) q ∙ cong (λ z → b z y') p)
    (λ y' q → J (λ y' q → refl ∙ cong (b x) q ≡ cong (b x) q ∙ refl) refl q)
    p _ q
