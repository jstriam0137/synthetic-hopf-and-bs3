{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.BivariateCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Data.FinData.DepFinVec
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.CoefficientSequences
open import HopfInvariantOne.SteenrodSource.CoefficientFunctions

-- The coefficient indexed by the output degree is the constant coefficient.
-- These are paths in the actual Eilenberg--Mac Lane space, not equalities
-- asserted only after passing to cohomology or truncating the coefficient.
abstract
  decode-at-zero : (n : ℕ) (v : EM ℤ/2 ˣ n)
    → decode n v (0ₖ 1) ≡ lastˣ (EM ℤ/2) n v
  decode-at-zero zero v = decode-zero v (0ₖ 1)
  decode-at-zero (suc n) v = decode-step-mul n v (0ₖ 1)
    ∙ cong (_+ₖ v .snd) (mul-zero-left 1 n (decode n (v .fst) (0ₖ 1)))
    ∙ lUnitₖ (suc n) (v .snd)

  extract-top : (n : ℕ) (f : EM ℤ/2 1 → EM ℤ/2 n)
    → extract n f n ≡ f (0ₖ 1)
  extract-top n f = extract-encode-function n f n
    ∙ coefficient-last n (encode-function n f)
    ∙ sym (decode-at-zero n (encode-function n f))
    ∙ decode-encode-function n f (0ₖ 1)

private
  not-self-offset : (r x : ℕ) → ¬ (x ≡ suc (r + x))
  not-self-offset r x = <→≢ {n = x} {m = suc (r + x)} (r , +-suc r x)

-- Interchange of coefficient extraction in two independent RP∞ variables.
-- The parameters r and s are powers of the variables; k is the degree of
-- their common coefficient. The proof uses the actual Horner equivalence.
private
  extract-interchange-proof : (r s k : ℕ)
    (f : (t u : EM ℤ/2 1) → EM ℤ/2 (r + (s + k)))
    → extract (s + k)
        (λ u → extract (r + (s + k)) (λ t → f t u) (s + k)) k
      ≡ extract (r + k)
        (λ t → extract (r + (s + k)) (λ u → f t u) (r + k)) k
  extract-interchange-proof zero s k f =
    cong (λ g → extract (s + k) g k)
      (funExt λ u → extract-top (s + k) (λ t → f t u))
    ∙ sym (extract-top k (λ t → extract (s + k) (λ u → f t u) k))
  extract-interchange-proof (suc r) s k f =
    left-reduction ∙ extract-interchange-proof r s k g ∙ sym right-reduction
    where
    N : ℕ
    N = r + (s + k)

    g : (t u : EM ℤ/2 1) → EM ℤ/2 N
    g t u = decode N (encode-function (suc N) (λ t → f t u) .fst) t

    h : EM ℤ/2 1 → EM ℤ/2 (suc N)
    h u = encode-function (suc N) (λ t → f t u) .snd

    horner : (t u : EM ℤ/2 1)
      → f t u ≡ mul 1 N t (g t u) +ₖ h u
    horner t u = function-Horner N (λ t → f t u) t

    extract-left : (u : EM ℤ/2 1)
      → extract (suc N) (λ t → f t u) (s + k)
        ≡ extract N (λ t → g t u) (s + k)
    extract-left u =
      cong (λ v → extract (suc N) v (s + k)) (funExt λ t → horner t u)
      ∙ extract-add (suc N) (λ t → mul 1 N t (g t u)) (λ _ → h u) (s + k)
      ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = s + k})
          (extract-variable N (λ t → g t u) (s + k))
          (extract-constant-off (suc N) (h u) (s + k) (not-self-offset r (s + k)))
      ∙ rUnitₖ (s + k) (extract N (λ t → g t u) (s + k))

    left-reduction :
      extract (s + k) (λ u → extract (suc N) (λ t → f t u) (s + k)) k
      ≡ extract (s + k) (λ u → extract N (λ t → g t u) (s + k)) k
    left-reduction = cong (λ v → extract (s + k) v k) (funExt extract-left)

    q : EM ℤ/2 1 → EM ℤ/2 (r + k)
    q t = extract N (λ u → g t u) (r + k)

    c : EM ℤ/2 (suc (r + k))
    c = extract (suc N) h (suc (r + k))

    extract-right : (t : EM ℤ/2 1)
      → extract (suc N) (λ u → f t u) (suc (r + k))
        ≡ mul 1 (r + k) t (q t) +ₖ c
    extract-right t =
      cong (λ v → extract (suc N) v (suc (r + k))) (funExt (horner t))
      ∙ extract-add (suc N) (λ u → mul 1 N t (g t u)) h (suc (r + k))
      ∙ cong (_+ₖ c) (extract-fixed-suc N t (g t) (r + k))

    right-reduction :
      extract (suc (r + k))
        (λ t → extract (suc N) (λ u → f t u) (suc (r + k))) k
      ≡ extract (r + k) q k
    right-reduction =
      cong (λ v → extract (suc (r + k)) v k) (funExt extract-right)
      ∙ extract-add (suc (r + k)) (λ t → mul 1 (r + k) t (q t)) (λ _ → c) k
      ∙ cong₂ (_+ₖ_ {G = ℤ/2} {n = k})
          (extract-variable (r + k) q k)
          (extract-constant-off (suc (r + k)) c k (not-self-offset r k))
      ∙ rUnitₖ k (extract (r + k) q k)

abstract
  extract-interchange : (r s k : ℕ)
    (f : (t u : EM ℤ/2 1) → EM ℤ/2 (r + (s + k)))
    → extract (s + k)
        (λ u → extract (r + (s + k)) (λ t → f t u) (s + k)) k
      ≡ extract (r + k)
        (λ t → extract (r + (s + k)) (λ u → f t u) (r + k)) k
  extract-interchange = extract-interchange-proof
