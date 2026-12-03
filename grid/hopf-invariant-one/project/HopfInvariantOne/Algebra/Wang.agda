{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Wang where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Algebra.Ring.Base
open import Cubical.Algebra.Ring.Properties
open import Cubical.Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
import Cubical.HITs.PropositionalTruncation as PT

private
  variable
    ℓ : Level

-- This record is an OPEN interface. In the intended application its carrier
-- is the total Ext ring, h are the standard classes, and δ is geometric d₂.
-- Constructing that instance is not claimed by the generic theorem below.
record WangInput (R : Ring ℓ) : Type ℓ where
  open RingStr (snd R)
  field
    h : ℕ → ⟨ R ⟩
    δ : ⟨ R ⟩ → ⟨ R ⟩
    δ-zero : δ 0r ≡ 0r

    -- Only these products of filtration-one generators are used.  The
    -- finite six-layer construction need not supply a derivation on the
    -- whole Ext ring or any differential beyond filtrations one and two.
    leibniz : (k : ℕ)
      → δ (h (4 +ℕ k) · h (5 +ℕ k))
        ≡ δ (h (4 +ℕ k)) · h (5 +ℕ k)
          + h (4 +ℕ k) · δ (h (5 +ℕ k))

    adjacent : (k : ℕ) → h (4 +ℕ k) · h (5 +ℕ k) ≡ 0r
    cubic : (k : ℕ)
      → (h (3 +ℕ k) · h (3 +ℕ k)) · h (5 +ℕ k)
      ≡ (h (4 +ℕ k) · h (4 +ℕ k)) · h (4 +ℕ k)
    cubic-nonzero : (k : ℕ)
      → h 0 · ((h (4 +ℕ k) · h (4 +ℕ k)) · h (4 +ℕ k)) ≡ 0r
      → ⊥

    -- This is precisely the two-element consequence of the third Ext line.
    -- Only mere existence of the alternative is needed; no choice is made.
    target-line : (k : ℕ)
      → PT.∥ (δ (h (5 +ℕ k)) ≡ 0r)
           ⊎ (δ (h (5 +ℕ k)) ≡ h 0 · (h (4 +ℕ k) · h (4 +ℕ k))) ∥₁

    base : δ (h 4) ≡ h 0 · (h 3 · h 3)
    base-nonzero : h 0 · (h 3 · h 3) ≡ 0r → ⊥

module Consequences (R : Ring ℓ) (W : WangInput R) where
  open RingStr (snd R)
  open RingTheory R
  open WangInput W

  next-nonzero : (k : ℕ)
    → δ (h (4 +ℕ k)) ≡ h 0 · (h (3 +ℕ k) · h (3 +ℕ k))
    → δ (h (5 +ℕ k)) ≡ 0r → ⊥
  next-nonzero k previous next-zero = cubic-nonzero k
    (sym first-term ∙ sym (+IdR _) ∙ cong (_ +_) (sym last-term) ∙ sum-zero)
    where
    first-term : δ (h (4 +ℕ k)) · h (5 +ℕ k)
      ≡ h 0 · ((h (4 +ℕ k) · h (4 +ℕ k)) · h (4 +ℕ k))
    first-term = cong (_· h (5 +ℕ k)) previous
      ∙ sym (·Assoc _ _ _) ∙ cong (h 0 ·_) (cubic k)

    last-term : h (4 +ℕ k) · δ (h (5 +ℕ k)) ≡ 0r
    last-term = cong (h (4 +ℕ k) ·_) next-zero
      ∙ 0RightAnnihilates (h (4 +ℕ k))

    sum-zero : δ (h (4 +ℕ k)) · h (5 +ℕ k)
      + h (4 +ℕ k) · δ (h (5 +ℕ k)) ≡ 0r
    sum-zero = sym (leibniz k) ∙ cong δ (adjacent k) ∙ δ-zero

  step : (k : ℕ)
    → δ (h (4 +ℕ k)) ≡ h 0 · (h (3 +ℕ k) · h (3 +ℕ k))
    → δ (h (5 +ℕ k)) ≡ h 0 · (h (4 +ℕ k) · h (4 +ℕ k))
  step k previous = PT.rec (is-set _ _) choose (target-line k)
    where
    choose : (δ (h (5 +ℕ k)) ≡ 0r)
      ⊎ (δ (h (5 +ℕ k)) ≡ h 0 · (h (4 +ℕ k) · h (4 +ℕ k)))
      → δ (h (5 +ℕ k)) ≡ h 0 · (h (4 +ℕ k) · h (4 +ℕ k))
    choose (inl p) = Empty.rec (next-nonzero k previous p)
    choose (inr p) = p

  differential : (k : ℕ)
    → δ (h (4 +ℕ k)) ≡ h 0 · (h (3 +ℕ k) · h (3 +ℕ k))
  differential zero = base
  differential (suc k) = step k (differential k)

  nonvanishing : (k : ℕ) → δ (h (4 +ℕ k)) ≡ 0r → ⊥
  nonvanishing zero p = base-nonzero (sym base ∙ p)
  nonvanishing (suc k) = next-nonzero k (differential k)

  target-nonzero : (k : ℕ)
    → h 0 · (h (3 +ℕ k) · h (3 +ℕ k)) ≡ 0r → ⊥
  target-nonzero k p = nonvanishing k (differential k ∙ p)
