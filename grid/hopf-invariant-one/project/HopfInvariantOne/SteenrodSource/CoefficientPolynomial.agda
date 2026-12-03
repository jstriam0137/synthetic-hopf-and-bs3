{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientPolynomial where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientTransport
open import HopfInvariantOne.SteenrodSource.CoefficientAlgebra using (shuffle-addition)

-- Polynomial operations are defined by finite algebraic recursion. None
-- uses the projective coefficient isomorphism, its inverse, or any Sq.
zero-vector : (n : ℕ) → EM ℤ/2 ˣ n
zero-vector = EM-ℤ/2ˣ∙

add-vector : (n : ℕ) → EM ℤ/2 ˣ n → EM ℤ/2 ˣ n → EM ℤ/2 ˣ n
add-vector zero a b = _+ₖ_ {G = ℤ/2} {n = 0} a b
add-vector (suc n) (v , a) (w , b) = add-vector n v w , a +ₖ b

constant-vector : (n : ℕ) → EM ℤ/2 n → EM ℤ/2 ˣ n
constant-vector zero a = a
constant-vector (suc n) a = zero-vector n , a

scale-right : (c n : ℕ) → EM ℤ/2 c → EM ℤ/2 ˣ n → EM ℤ/2 ˣ (n + c)
scale-right c zero b a = constant-vector c (mul 0 c a b)
scale-right c (suc n) b (v , a) = scale-right c n b v , mul (suc n) c a b

scale-left : (c n : ℕ) → EM ℤ/2 c → EM ℤ/2 ˣ n → EM ℤ/2 ˣ (c + n)
scale-left c n b v = subst (EM ℤ/2 ˣ_) (+-comm n c) (scale-right c n b v)

product-vector : (n m : ℕ) → EM ℤ/2 ˣ n → EM ℤ/2 ˣ m → EM ℤ/2 ˣ (n + m)
product-vector zero m a w = scale-left 0 m a w
product-vector (suc n) m (v , a) w = add-vector (suc (n + m))
  (raise-total (n + m) (product-vector n m v w)) (scale-left (suc n) m a w)

abstract
  decode-zero-vector : (n : ℕ) (t : EM ℤ/2 1) → decode n (zero-vector n) t ≡ 0ₖ n
  decode-zero-vector zero t = decode-zero (0ₖ {G = ℤ/2} 0) t
  decode-zero-vector (suc n) t = decode-step-mul n (zero-vector (suc n)) t
    ∙ cong (λ z → _+ₖ_ {G = ℤ/2} {n = suc n} z (0ₖ (suc n)))
        (cong (mul 1 n t) (decode-zero-vector n t) ∙ mul-zero-right 1 n t)
    ∙ rUnitₖ (suc n) (0ₖ (suc n))

  decode-add-vector : (n : ℕ) (v w : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
    → decode n (add-vector n v w) t ≡ decode n v t +ₖ decode n w t
  decode-add-vector zero a b t = decode-zero (_+ₖ_ {G = ℤ/2} {n = 0} a b) t
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = 0}) (sym (decode-zero a t)) (sym (decode-zero b t))
  decode-add-vector (suc n) (v , a) (w , b) t =
    decode-step-mul n (add-vector (suc n) (v , a) (w , b)) t
    ∙ cong (λ z → _+ₖ_ {G = ℤ/2} {n = suc n} z (a +ₖ b))
        (cong (mul 1 n t) (decode-add-vector n v w t)
          ∙ mul-distrib-left 1 n t (decode n v t) (decode n w t))
    ∙ shuffle-addition (suc n) (mul 1 n t (decode n v t)) (mul 1 n t (decode n w t)) a b
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = suc n})
        (sym (decode-step-mul n (v , a) t)) (sym (decode-step-mul n (w , b) t))

  decode-constant : (n : ℕ) (a : EM ℤ/2 n) (t : EM ℤ/2 1)
    → decode n (constant-vector n a) t ≡ a
  decode-constant zero a t = decode-zero a t
  decode-constant (suc n) a t = decode-step-mul n (constant-vector (suc n) a) t
    ∙ cong (λ z → _+ₖ_ {G = ℤ/2} {n = suc n} z a)
        (cong (mul 1 n t) (decode-zero-vector n t) ∙ mul-zero-right 1 n t)
    ∙ lUnitₖ (suc n) a

  decode-scale-right : (c n : ℕ) (b : EM ℤ/2 c) (v : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
    → decode (n + c) (scale-right c n b v) t ≡ mul n c (decode n v t) b
  decode-scale-right c zero b a t = decode-constant c (mul 0 c a b) t
    ∙ cong (λ z → mul 0 c z b) (sym (decode-zero a t))
  decode-scale-right c (suc n) b (v , a) t =
    decode-step-mul (n + c) (scale-right c (suc n) b (v , a)) t
    ∙ cong (λ z → _+ₖ_ {G = ℤ/2} {n = suc (n + c)} z (mul (suc n) c a b))
        (cong (mul 1 (n + c) t) (decode-scale-right c n b v t)
          ∙ mul-assoc 1 n c t (decode n v t) b)
    ∙ sym (mul-distrib-right (suc n) c (mul 1 n t (decode n v t)) a b)
    ∙ cong (λ z → mul (suc n) c z b) (sym (decode-step-mul n (v , a) t))

  decode-scale-left : (c n : ℕ) (b : EM ℤ/2 c) (v : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
    → decode (c + n) (scale-left c n b v) t ≡ mul c n b (decode n v t)
  decode-scale-left c n b v t = decode-degree (+-comm n c) (scale-right c n b v) t
    ∙ cong (subst (EM ℤ/2) (+-comm n c)) (decode-scale-right c n b v t)
    ∙ fromPathP (mul-comm n c (decode n v t) b)

  decode-product-vector : (n m : ℕ) (v : EM ℤ/2 ˣ n) (w : EM ℤ/2 ˣ m) (t : EM ℤ/2 1)
    → decode (n + m) (product-vector n m v w) t ≡ mul n m (decode n v t) (decode m w t)
  decode-product-vector zero m a w t = decode-scale-left 0 m a w t
    ∙ cong (λ z → mul 0 m z (decode m w t)) (sym (decode-zero a t))
  decode-product-vector (suc n) m (v , a) w t =
    decode-add-vector (suc (n + m)) (raise-total (n + m) (product-vector n m v w))
      (scale-left (suc n) m a w) t
    ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = suc (n + m)})
        (decode-raise-total (n + m) (product-vector n m v w) t
          ∙ cong (mul 1 (n + m) t) (decode-product-vector n m v w t)
          ∙ mul-assoc 1 n m t (decode n v t) (decode m w t))
        (decode-scale-left (suc n) m a w t)
    ∙ sym (mul-distrib-right (suc n) m (mul 1 n t (decode n v t)) a (decode m w t))
    ∙ cong (λ z → mul (suc n) m z (decode m w t)) (sym (decode-step-mul n (v , a) t))

  encode-product-vector : (n m : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (g : EM ℤ/2 1 → EM ℤ/2 m)
    → Iso.fun (RP→EM-ℤ/2-CharacIso (n + m)) (λ t → mul n m (f t) (g t))
      ≡ product-vector n m (Iso.fun (RP→EM-ℤ/2-CharacIso n) f) (Iso.fun (RP→EM-ℤ/2-CharacIso m) g)
  encode-product-vector n m f g = encode-from-evaluation (n + m)
    (λ t → mul n m (f t) (g t)) _
    (λ t → decode-product-vector n m _ _ t
      ∙ cong₂ (mul n m) (decode-reconstruction n f t) (decode-reconstruction m g t))
