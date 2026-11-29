{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.FiberCoordinates where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma

coordinate-fiber : {ℓX ℓY ℓA ℓB : Level}
  {X : Type ℓX} {Y : Type ℓY} {A : Type ℓA} {B : Type ℓB}
  (f : X → Y) (g : A → B) (e : X ≃ A) (h : Y ≃ B)
  (natural : (x : X) → fst h (f x) ≡ g (fst e x))
  (y : Y) → fiber f y ≃ fiber g (fst h y)
coordinate-fiber {X = X} {A = A} f g e h natural y = compEquiv
  (Σ-cong-equiv-snd {A = X} {B = λ x → f x ≡ y} {B' = λ x → g (fst e x) ≡ fst h y}
    (λ x → compEquiv (congEquiv h) (compPathlEquiv (sym (natural x)))))
  (Σ-cong-equiv-fst {A = X} {A' = A} {B = λ a → g a ≡ fst h y} e)

coordinate-fiber-point : {ℓX ℓY ℓA ℓB : Level}
  {X : Type ℓX} {Y : Type ℓY} {A : Type ℓA} {B : Type ℓB}
  (f : X → Y) (g : A → B) (e : X ≃ A) (h : Y ≃ B)
  (natural : (x : X) → fst h (f x) ≡ g (fst e x))
  (y : Y) (z : fiber f y)
  → fst (fst (coordinate-fiber f g e h natural y) z) ≡ fst e (fst z)
coordinate-fiber-point f g e h natural y z = refl
