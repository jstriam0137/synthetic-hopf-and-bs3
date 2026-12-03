{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientLinear where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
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

open PlusBis

abstract
  decode-step-mul : (n : ℕ) (v : EM ℤ/2 ˣ (suc n)) (t : EM ℤ/2 1)
    → decode (suc n) v t ≡ mul 1 n t (decode n (v .fst) t) +ₖ v .snd
  decode-step-mul n v t = decode-step n v t
    ∙ cong (λ z → _+ₖ_ {G = ℤ/2} {n = suc n} z (v .snd))
        (sym (mul-source 1 n t (decode n (v .fst) t)))

-- Multiplication of every coefficient by a degree-one element, including
-- an initial zero coefficient in degree zero.
shift-one : (n : ℕ) → EM ℤ/2 1 → EM ℤ/2 ˣ n → EM ℤ/2 ˣ (suc n)
shift-one zero e a = 0ₖ {G = ℤ/2} 0 , mul 1 0 e a
shift-one (suc n) e (v , a) = shift-one n e v , mul 1 (suc n) e a

abstract
  commute-linear : (n : ℕ) (t e : EM ℤ/2 1) (a : EM ℤ/2 n)
    → mul 1 (suc n) t (mul 1 n e a)
      ≡ mul 1 (suc n) e (mul 1 n t a)
  commute-linear n t e a =
    mul-assoc 1 1 n t e a
    ∙ cong (λ z → mul 2 n z a)
        (sym (transportRefl (mul 1 1 t e))
          ∙ cong (λ p → subst (EM ℤ/2) p (mul 1 1 t e))
              (isSetℕ _ _ refl (+-comm 1 1))
          ∙ fromPathP (mul-comm 1 1 t e))
    ∙ sym (mul-assoc 1 1 n e t a)

  decode-shift-one : (n : ℕ) (e : EM ℤ/2 1) (v : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
    → decode (suc n) (shift-one n e v) t ≡ mul 1 n e (decode n v t)
  decode-shift-one zero e a t =
    decode-step-mul 0 (shift-one 0 e a) t
    ∙ cong (_+ₖ mul 1 0 e a)
        (cong (mul 1 0 t) (decode-zero (0ₖ {G = ℤ/2} 0) t)
          ∙ mul-zero-right 1 0 t)
    ∙ lUnitₖ 1 (mul 1 0 e a)
    ∙ cong (mul 1 0 e) (sym (decode-zero a t))
  decode-shift-one (suc n) e (v , a) t =
    decode-step-mul (suc n) (shift-one (suc n) e (v , a)) t
    ∙ cong (_+ₖ mul 1 (suc n) e a)
        (cong (mul 1 (suc n) t) (decode-shift-one n e v t)
          ∙ commute-linear n t e (decode n v t))
    ∙ sym (mul-distrib-left 1 (suc n) e (mul 1 n t (decode n v t)) a)
    ∙ cong (mul 1 (suc n) e) (sym (decode-step-mul n (v , a) t))

  encode-shift-one : (n : ℕ) (e : EM ℤ/2 1) (f : EM ℤ/2 1 → EM ℤ/2 n)
    → Iso.fun (RP→EM-ℤ/2-CharacIso (suc n)) (λ t → mul 1 n e (f t))
      ≡ shift-one n e (Iso.fun (RP→EM-ℤ/2-CharacIso n) f)
  encode-shift-one n e f = encode-from-evaluation (suc n)
    (λ t → mul 1 n e (f t))
    (shift-one n e (Iso.fun (RP→EM-ℤ/2-CharacIso n) f))
    (λ t → decode-shift-one n e _ t
      ∙ cong (mul 1 n e) (decode-reconstruction n f t))

-- Multiplication by the universal degree-one class raises the total
-- polynomial degree and appends a zero, leaving coefficient degrees fixed.
raise-total : (n : ℕ) → EM ℤ/2 ˣ n → EM ℤ/2 ˣ (suc n)
raise-total n v = v , 0ₖ (suc n)

abstract
  decode-raise-total : (n : ℕ) (v : EM ℤ/2 ˣ n) (t : EM ℤ/2 1)
    → decode (suc n) (raise-total n v) t ≡ mul 1 n t (decode n v t)
  decode-raise-total n v t = decode-step-mul n (raise-total n v) t
    ∙ rUnitₖ (suc n) (mul 1 n t (decode n v t))

  encode-raise-total : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n)
    → Iso.fun (RP→EM-ℤ/2-CharacIso (suc n)) (λ t → mul 1 n t (f t))
      ≡ raise-total n (Iso.fun (RP→EM-ℤ/2-CharacIso n) f)
  encode-raise-total n f = encode-from-evaluation (suc n)
    (λ t → mul 1 n t (f t))
    (raise-total n (Iso.fun (RP→EM-ℤ/2-CharacIso n) f))
    (λ t → decode-raise-total n _ t
      ∙ cong (mul 1 n t) (decode-reconstruction n f t))
