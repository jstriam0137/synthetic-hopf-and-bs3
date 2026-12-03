{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.CoefficientFunctions where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CoefficientTransport
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientPolynomial
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientShifts

abstract
  extract : (n : ℕ) → (EM ℤ/2 1 → EM ℤ/2 n) → (k : ℕ) → EM ℤ/2 k
  extract n f k = coefficient n (Iso.fun (RP→EM-ℤ/2-CharacIso n) f) k

  extract-source : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (k : ℕ)
    → extract n f k ≡ coefficient n (Iso.fun (RP→EM-ℤ/2-CharacIso n) f) k
  extract-source n f k = refl

  extract-evaluation : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (v : EM ℤ/2 ˣ n)
    → ((t : EM ℤ/2 1) → decode n v t ≡ f t)
    → (k : ℕ) → extract n f k ≡ coefficient n v k
  extract-evaluation n f v p k = cong (λ w → coefficient n w k) (encode-from-evaluation n f v p)

  extract-decode : (n : ℕ) (v : EM ℤ/2 ˣ n) (k : ℕ)
    → extract n (decode n v) k ≡ coefficient n v k
  extract-decode n v = extract-evaluation n (decode n v) v (λ _ → refl)

  extract-zero : (n k : ℕ) → extract n (λ _ → 0ₖ n) k ≡ 0ₖ k
  extract-zero n k = extract-evaluation n _ (zero-vector n) (decode-zero-vector n) k
    ∙ coefficient-zero n k

  extract-add : (n : ℕ) (f g : EM ℤ/2 1 → EM ℤ/2 n) (k : ℕ)
    → extract n (λ t → f t +ₖ g t) k ≡ extract n f k +ₖ extract n g k
  extract-add n f g k = extract-evaluation n _ (add-vector n v w)
    (λ t → decode-add-vector n v w t
      ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = n}) (decode-reconstruction n f t) (decode-reconstruction n g t)) k
    ∙ coefficient-add n v w k
    where
    v : EM ℤ/2 ˣ n
    v = Iso.fun (RP→EM-ℤ/2-CharacIso n) f
    w : EM ℤ/2 ˣ n
    w = Iso.fun (RP→EM-ℤ/2-CharacIso n) g

  extract-degree : {n m : ℕ} (p : n ≡ m) (f : EM ℤ/2 1 → EM ℤ/2 n) (k : ℕ)
    → extract m (λ t → subst (EM ℤ/2) p (f t)) k ≡ extract n f k
  extract-degree {n} {m} p f k = extract-evaluation m _ (subst (EM ℤ/2 ˣ_) p v)
    (λ t → decode-degree p v t ∙ cong (subst (EM ℤ/2) p) (decode-reconstruction n f t)) k
    ∙ coefficient-degree p v k
    where
    v : EM ℤ/2 ˣ n
    v = Iso.fun (RP→EM-ℤ/2-CharacIso n) f

  extract-above : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (k : ℕ) → n < k
    → extract n f k ≡ 0ₖ k
  extract-above n f k p = coefficient-above n _ k p

  extract-constant : (n : ℕ) (a : EM ℤ/2 n)
    → extract n (λ _ → a) n ≡ a
  extract-constant n a = extract-evaluation n _ (constant-vector n a) (decode-constant n a) n
    ∙ coefficient-constant-top n a

  extract-constant-off : (n : ℕ) (a : EM ℤ/2 n) (k : ℕ) → ¬ (k ≡ n)
    → extract n (λ _ → a) k ≡ 0ₖ k
  extract-constant-off n a k neq = extract-evaluation n _ (constant-vector n a) (decode-constant n a) k
    ∙ coefficient-constant-off n a k neq

  extract-variable : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (k : ℕ)
    → extract (suc n) (λ t → mul 1 n t (f t)) k ≡ extract n f k
  extract-variable n f k = cong (λ v → coefficient (suc n) v k) (encode-raise-total n f)
    ∙ coefficient-raise n _ k

  extract-fixed-zero : (n : ℕ) (e : EM ℤ/2 1) (f : EM ℤ/2 1 → EM ℤ/2 n)
    → extract (suc n) (λ t → mul 1 n e (f t)) 0 ≡ 0ₖ 0
  extract-fixed-zero n e f = cong (λ v → coefficient (suc n) v 0) (encode-shift-one n e f)
    ∙ coefficient-shift-zero n e _

  extract-fixed-suc : (n : ℕ) (e : EM ℤ/2 1) (f : EM ℤ/2 1 → EM ℤ/2 n) (k : ℕ)
    → extract (suc n) (λ t → mul 1 n e (f t)) (suc k)
      ≡ mul 1 k e (extract n f k)
  extract-fixed-suc n e f k = cong (λ v → coefficient (suc n) v (suc k)) (encode-shift-one n e f)
    ∙ coefficient-shift-suc n e _ k

abstract
  encode-function : (n : ℕ) → (EM ℤ/2 1 → EM ℤ/2 n) → EM ℤ/2 ˣ n
  encode-function n = Iso.fun (RP→EM-ℤ/2-CharacIso n)

  encode-function-source : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n)
    → encode-function n f ≡ Iso.fun (RP→EM-ℤ/2-CharacIso n) f
  encode-function-source n f = refl

  decode-encode-function : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (t : EM ℤ/2 1)
    → decode n (encode-function n f) t ≡ f t
  decode-encode-function = decode-reconstruction

  extract-encode-function : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n) (k : ℕ)
    → extract n f k ≡ coefficient n (encode-function n f) k
  extract-encode-function n f k = refl

  function-Horner : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 (suc n)) (t : EM ℤ/2 1)
    → f t ≡ mul 1 n t (decode n (encode-function (suc n) f .fst) t)
      +ₖ (encode-function (suc n) f .snd)
  function-Horner n f t = sym (decode-reconstruction (suc n) f t)
    ∙ decode-step-mul n (encode-function (suc n) f) t
