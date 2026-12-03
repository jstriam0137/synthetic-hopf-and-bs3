{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CanonicalDiagonalDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; +-zero; +-suc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+ʳ; ≤-refl; ≤-trans; zero-≤; ≤-sucℕ;
  suc-≤-suc; pred-≤-pred; splitℕ-≤; ≤-+-cancelˡ; ¬-<-zero)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Continuation.FirstMixedWindow as Window

module At (b c w : ℕ) (fits : w ≤ b) where
  private
    module R = Window.Range b c w fits using (module B)
    module B = R.B
    cap = (13 + b) + c
    positive : (n : ℕ) → 1 ≤ n → suc (predℕ n) ≡ n
    positive zero no = Empty.rec (¬-<-zero no)
    positive (suc n) le = refl

    decrease : (k n : ℕ) → B.upper (k + n) ≤ B.upper n
    decrease zero n = ≤-refl
    decrease (suc k) n = ≤-trans (B.descending (k + n)) (decrease k n)

    nonempty : (n : ℕ) → n ≤ 5 → 1 ≤ B.upper n
    nonempty n (r , eq) = ≤-trans (suc-≤-suc zero-≤)
      (subst (λ z → B.upper z ≤ B.upper n) eq (decrease r n))

    sum : (n : ℕ) → n ≤ 5 → B.upper n + n ≡ B.upper 0
    sum zero le = +-zero (B.upper 0)
    sum (suc n) le = +-suc (B.upper (suc n)) n ∙ cong (_+ n) (positive (B.upper n) (nonempty n before)) ∙ sum n before
      where before = ≤-trans ≤-sucℕ le

  cover : (n d : ℕ) → n ≤ 5 → d ≤ B.upper n →
    (d + (n + 0) ≤ cap) ⊎ (Σ[ r ∈ ℕ ] (r ≤ w) × (d + (n + 0) ≡ (7 + b) + ((7 + c) + r)))
  cover n d depth bound with splitℕ-≤ (suc cap) (d + (n + 0))
  ... | inr small = inl (pred-≤-pred small)
  ... | inl (r , eq) = inr (r , excess , sym eq ∙ shape)
    where
    shape : r + suc cap ≡ (7 + b) + ((7 + c) + r)
    shape = solveℕ!
    ceiling : B.upper 0 ≡ suc cap + w
    ceiling = solveℕ!
    weight : d + n ≡ suc cap + r
    weight = cong (d +_) (sym (+-zero n)) ∙ sym eq ∙ +-comm r (suc cap)
    excess : r ≤ w
    excess = ≤-+-cancelˡ {k = suc cap} (subst2 _≤_ weight (sum n depth ∙ ceiling) (≤-+ʳ {k = n} bound))
