{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridUnitAlgebra where

-- Scalar and unit identities for the same four coordinate products.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Int as Z
open import Hopf.Spheres.Index using (AlgebraCase)
import Hopf.Algebra.FiniteAlgebra as Algebra
open import Hopf.Geometry.GridBilinear using (vector-add; product-add-left; product-add-right)
module A = Algebra.Integer

vector-zero : {a : AlgebraCase} → A.Coordinates a
vector-zero _ = Z.pos 0

vector-unit : (a : AlgebraCase) → A.Coordinates a
vector-unit a = A.coordinates a (A.unit a)

scale : {a : AlgebraCase} → ℕ → A.Coordinates a → A.Coordinates a
scale n x i = Z.pos n Z.· x i

product-zero-left : (a : AlgebraCase) (x : A.Coordinates a) → A.vector-product a vector-zero x ≡ vector-zero
product-zero-left a x = funExt λ i → sym
  (Z.inj-z+ {z = A.vector-product a vector-zero x i} {l = Z.pos 0}
    {n = A.vector-product a vector-zero x i}
    (cong (λ v → v i) (product-add-left a vector-zero vector-zero x)))

product-zero-right : (a : AlgebraCase) (x : A.Coordinates a) → A.vector-product a x vector-zero ≡ vector-zero
product-zero-right a x = funExt λ i → sym
  (Z.inj-z+ {z = A.vector-product a x vector-zero i} {l = Z.pos 0}
    {n = A.vector-product a x vector-zero i}
    (cong (λ v → v i) (product-add-right a x vector-zero vector-zero)))

product-scale-left : (a : AlgebraCase) (n : ℕ) (x y : A.Coordinates a) →
  A.vector-product a (scale n x) y ≡ scale n (A.vector-product a x y)
product-scale-left a zero x y = product-zero-left a y
product-scale-left a (suc n) x y = product-add-left a x (scale n x) y ∙
  cong (vector-add (A.vector-product a x y)) (product-scale-left a n x y)

product-scale-right : (a : AlgebraCase) (n : ℕ) (x y : A.Coordinates a) →
  A.vector-product a x (scale n y) ≡ scale n (A.vector-product a x y)
product-scale-right a zero x y = product-zero-right a x
product-scale-right a (suc n) x y = product-add-right a x y (scale n y) ∙
  cong (vector-add (A.vector-product a x y)) (product-scale-right a n x y)

product-unit-left : (a : AlgebraCase) (x : A.Coordinates a) → A.vector-product a (vector-unit a) x ≡ x
product-unit-left a x =
  cong (λ u → A.coordinates a (A.multiply a u (A.from-coordinates a x)))
    (A.from-coordinates-to a (A.unit a)) ∙
  cong (A.coordinates a) (A.unit-left a (A.from-coordinates a x)) ∙ A.coordinates-from a x

product-unit-right : (a : AlgebraCase) (x : A.Coordinates a) → A.vector-product a x (vector-unit a) ≡ x
product-unit-right a x =
  cong (λ u → A.coordinates a (A.multiply a (A.from-coordinates a x) u))
    (A.from-coordinates-to a (A.unit a)) ∙
  cong (A.coordinates a) (A.unit-right a (A.from-coordinates a x)) ∙ A.coordinates-from a x

product-scaled-unit-left : (a : AlgebraCase) (n : ℕ) (x : A.Coordinates a) →
  A.vector-product a (scale n (vector-unit a)) x ≡ scale n x
product-scaled-unit-left a n x = product-scale-left a n (vector-unit a) x ∙
  cong (scale n) (product-unit-left a x)

product-scaled-unit-right : (a : AlgebraCase) (n : ℕ) (x : A.Coordinates a) →
  A.vector-product a x (scale n (vector-unit a)) ≡ scale n x
product-scaled-unit-right a n x = product-scale-right a n x (vector-unit a) ∙
  cong (scale n) (product-unit-right a x)
