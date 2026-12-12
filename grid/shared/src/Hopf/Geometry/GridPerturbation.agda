{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.GridPerturbation where

-- Quantitative variation of the actual product across a pair of cells.
-- Uses the multiplicative norm and bilinearity, uniformly in 1/2/4/8.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
import Cubical.Data.Nat as N
import Cubical.Data.Nat.Order as O
import Cubical.Data.FinData as F
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
import Cubical.Data.Int as Z
open import Cubical.Data.Sum using (inl; inr)
import Cubical.Data.Empty as Empty
open import Hopf.Spheres.Index using (AlgebraCase; coordinate-dimension)
import Hopf.Algebra.FiniteAlgebra as Algebra
open import Hopf.Geometry.GridEnergy
open import Hopf.Geometry.GridBilinear using (vector-subtract; product-coordinate-difference)
open import Hopf.Geometry.GridCoordinateBounds using (vertex-energy-upper; vertex-energy-diameter)
import Hopf.Geometry.GridSigns as Signs

mul-right-strict : {a b c : ℕ} → a O.< b → 0 O.< c → a N.· c O.< b N.· c
mul-right-strict {c = zero} h positive = Empty.rec (O.¬-<-zero positive)
mul-right-strict {c = suc c} h positive = O.<-·ʳ h

mul-left-strict : {a b c : ℕ} → a O.< b → 0 O.< c → c N.· a O.< c N.· b
mul-left-strict {a} {b} {c} h positive =
  subst2 O._<_ (N.·-comm a c) (N.·-comm b c) (mul-right-strict h positive)

square-reflects-order : {a b : ℕ} → square a O.≤ square b → a O.≤ b
square-reflects-order {a} {b} h with O.splitℕ-≤ a b
... | inl p = p
... | inr p = Empty.rec (O.<-asym
  (O.≤<-trans (O.≤-·ʳ {k = b} (O.<-weaken p))
    (mul-left-strict {c = a} p (O.≤<-trans O.zero-≤ p))) h)

product-square-factor : (d r : ℕ) → d N.· (d N.· square r) ≡ square (d N.· r)
product-square-factor d r =
  cong (N._·_ d) (N.·-assoc d r r) ∙
  N.·-assoc d (d N.· r) r ∙
  cong (N._· r) (N.·-comm d (d N.· r)) ∙
  sym (N.·-assoc (d N.· r) d r)

coordinate-product-bound : (a : AlgebraCase) (x y : Algebra.Integer.Coordinates a)
  (A B M : ℕ) → energy x O.≤ A → energy y O.≤ B → A N.· B O.≤ square M →
  (i : F.Fin (coordinate-dimension a)) → abs (Algebra.Integer.vector-product a x y i) O.≤ M
coordinate-product-bound a x y A B M ex ey product-bound i = square-reflects-order
  (O.≤-trans (coordinate-energy-bound (Algebra.Integer.vector-product a x y) i)
    (O.≤-trans (subst (O._≤ (A N.· B)) (sym (energy-multiplicative a x y))
      (mul-monotone ex ey)) product-bound))

-- Scalar magnitude facts, following the constructive integer proofs
-- already used in the old pure finite Separation module.
private
  natural-difference-triangle : (m n : ℕ) → abs (m Z.ℕ- n) O.≤ m N.+ n
  natural-difference-triangle m zero = O.≤SumLeft
  natural-difference-triangle zero (suc n) = O.≤-refl
  natural-difference-triangle (suc m) (suc n) =
    subst (abs (m Z.ℕ- n) O.≤_) (sym (N.+-suc (suc m) n))
      (O.≤-suc (O.≤-suc (natural-difference-triangle m n)))

abs-positive-sum : (m n : ℕ) → abs (pos m Z.+ pos n) ≡ m N.+ n
abs-positive-sum m n = cong abs (sym (Z.pos+ m n))

abs-negative-sum : (m n : ℕ) → abs ((Z.- pos m) Z.+ (Z.- pos n)) ≡ m N.+ n
abs-negative-sum m n =
  cong abs (sym (Z.-Dist+ (pos m) (pos n))) ∙
  Z.abs- (pos m Z.+ pos n) ∙ abs-positive-sum m n

abs-triangle : (x y : ℤ) → abs (x Z.+ y) O.≤ abs x N.+ abs y
abs-triangle (pos m) (pos n) =
  subst (O._≤ (m N.+ n)) (sym (abs-positive-sum m n)) O.≤-refl
abs-triangle (pos m) (negsuc n) =
  subst (O._≤ (m N.+ suc n)) (cong abs (Z.pos- m (suc n))) (natural-difference-triangle m (suc n))
abs-triangle (negsuc m) (pos n) =
  subst2 O._≤_ (cong abs (Z.+Comm (pos n) (negsuc m))) (N.+-comm n (suc m))
    (abs-triangle (pos n) (negsuc m))
abs-triangle (negsuc m) (negsuc n) =
  subst (O._≤ (suc m N.+ suc n)) (sym (abs-negative-sum (suc m) (suc n))) O.≤-refl

module At (a : AlgebraCase) (radius : ℕ) where
  module G = Signs.At a radius
  open G using (Grid; Axis; Choice; dimension; value; product-at)

  variation-bound : ℕ
  variation-bound = dimension N.· radius N.+ dimension N.· radius

  delta-energy : (p : Grid) (b c : Choice) → energy (vector-subtract (value p b) (value p c)) O.≤ dimension
  delta-energy p b c = subst (energy (vector-subtract (value p b) (value p c)) O.≤_)
    (N.·-identityʳ dimension) (vertex-energy-diameter radius p b c)

  left-error-bound : (p q : Grid) (b b' c : Choice) (i : Axis) →
    abs (Algebra.Integer.vector-product a (vector-subtract (value p b) (value p b')) (value q c) i) O.≤ dimension N.· radius
  left-error-bound p q b b' c =
    coordinate-product-bound a (vector-subtract (value p b) (value p b')) (value q c)
      dimension (dimension N.· square radius) (dimension N.· radius)
      (delta-energy p b b') (vertex-energy-upper radius q c)
      (O.≤-reflexive (product-square-factor dimension radius))

  right-error-bound : (p q : Grid) (b c c' : Choice) (i : Axis) →
    abs (Algebra.Integer.vector-product a (value p b) (vector-subtract (value q c) (value q c')) i) O.≤ dimension N.· radius
  right-error-bound p q b c c' =
    coordinate-product-bound a (value p b) (vector-subtract (value q c) (value q c'))
      (dimension N.· square radius) dimension (dimension N.· radius)
      (vertex-energy-upper radius p b) (delta-energy q c c')
      (O.≤-reflexive (N.·-comm (dimension N.· square radius) dimension ∙ product-square-factor dimension radius))

  product-diameter : (p q : Grid) (b b' c c' : Choice) (i : Axis) →
    abs (product-at p q b c i Z.- product-at p q b' c' i) O.≤ variation-bound
  product-diameter p q b b' c c' i =
    subst (λ z → abs z O.≤ variation-bound)
      (sym (product-coordinate-difference a (value p b) (value p b') (value q c) (value q c') i))
      (O.≤-trans (abs-triangle
        (Algebra.Integer.vector-product a (vector-subtract (value p b) (value p b')) (value q c) i)
        (Algebra.Integer.vector-product a (value p b') (vector-subtract (value q c) (value q c')) i))
        (O.≤-+-≤ (left-error-bound p q b b' c i) (right-error-bound p q b' c c' i)))
