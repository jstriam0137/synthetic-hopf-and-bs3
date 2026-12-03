{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.PrimaryAdem where

-- The elementary primary obstruction from actual additive square maps
-- satisfying the displayed Adem equations. These algebraic laws are
-- explicit inputs; constructing them for synthetic cohomology and
-- constructing the two-cell Hopf/Thom class remain separate obligations.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; _∸_; _^_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order.Inductive using
  (_<ᵗ_; _≤ᵗ_; ≤ᵗ-refl; ≤ᵗ-trans; <ᵗsuc; <ᵗ-trans-suc; <ᵗ≤ᵗ-trans)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂; half)
import HopfInvariantOne.Algebra.PrimaryArithmetic as Arithmetic

private
  variable ℓ : Level

module Additive (G : AbGroup ℓ) where
  open AbGroupStr (G .snd) renaming (_+_ to _+G_)

  scale : Bool → G .fst → G .fst
  scale false x = 0g
  scale true x = x

  scale-zero : (b : Bool) → scale b 0g ≡ 0g
  scale-zero false = refl
  scale-zero true = refl

  sumBelow : ℕ → (ℕ → G .fst) → G .fst
  sumBelow zero f = 0g
  sumBelow (suc n) f = f n +G sumBelow n f

  -- Descending traversal agrees with the single surviving j=0 term.
  sum-only-zero-index : (n : ℕ) (f : ℕ → G .fst)
    → ((j : ℕ) → 0 <ᵗ j → j <ᵗ suc n → f j ≡ 0g)
    → sumBelow (suc n) f ≡ f 0
  sum-only-zero-index zero f vanish = +IdR (f 0)
  sum-only-zero-index (suc n) f vanish =
    cong₂ _+G_ (vanish (suc n) tt (<ᵗsuc {m = suc n}))
      (sum-only-zero-index n f (λ j positive bound →
        vanish j positive (<ᵗ-trans-suc {n = j} {m = suc n} bound)))
    ∙ +IdL (f 0)

record SquareAction (G : AbGroup ℓ) : Type ℓ where
  open Additive G
  field
    Sq : ℕ → AbGroupHom G G
    Sq-zero : (x : G .fst) → Sq 0 .fst x ≡ x
    adem : (a b : ℕ) → a <ᵗ 2 · b → (x : G .fst)
      → Sq a .fst (Sq b .fst x)
        ≡ sumBelow (suc (half a)) (λ j →
            scale (choose₂ (b ∸ suc j) (a ∸ (2 · j)))
              (Sq ((a + b) ∸ j) .fst (Sq j .fst x)))

-- Fixed operations can supply their two remaining laws without replacing
-- the maps by arbitrary fields. This is used by actual total cohomology.
record SquareLaws (G : AbGroup ℓ) (squares : ℕ → AbGroupHom G G) : Type ℓ where
  open Additive G
  field
    zeroth-identity : (x : G .fst) → squares 0 .fst x ≡ x
    adem : (a b : ℕ) → a <ᵗ 2 · b → (x : G .fst)
      → squares a .fst (squares b .fst x)
        ≡ sumBelow (suc (half a)) (λ j →
            scale (choose₂ (b ∸ suc j) (a ∸ (2 · j)))
              (squares ((a + b) ∸ j) .fst (squares j .fst x)))

-- When normalization has already been constructed, only the conventional
-- Adem identities are an input. These refer to the fixed operations.
record AdemLaws (G : AbGroup ℓ) (squares : ℕ → AbGroupHom G G) : Type ℓ where
  open Additive G
  field
    adem : (a b : ℕ) → a <ᵗ 2 · b → (x : G .fst)
      → squares a .fst (squares b .fst x)
        ≡ sumBelow (suc (half a)) (λ j →
            scale (choose₂ (b ∸ suc j) (a ∸ (2 · j)))
              (squares ((a + b) ∸ j) .fst (squares j .fst x)))

normalized-laws : (G : AbGroup ℓ) (squares : ℕ → AbGroupHom G G)
  → ((x : G .fst) → squares 0 .fst x ≡ x)
  → AdemLaws G squares → SquareLaws G squares
normalized-laws G squares normalization laws .SquareLaws.zeroth-identity = normalization
normalized-laws G squares normalization laws .SquareLaws.adem = AdemLaws.adem laws

action-from-laws : (G : AbGroup ℓ) (squares : ℕ → AbGroupHom G G)
  → SquareLaws G squares → SquareAction G
action-from-laws G squares laws .SquareAction.Sq = squares
action-from-laws G squares laws .SquareAction.Sq-zero = SquareLaws.zeroth-identity laws
action-from-laws G squares laws .SquareAction.adem = SquareLaws.adem laws

private
  half≤ : (n : ℕ) → half n ≤ᵗ n
  half≤ zero = tt
  half≤ (suc zero) = tt
  half≤ (suc (suc n)) = <ᵗ-trans-suc {n = half n} {m = suc n} (half≤ n)

  ≤<trans : {a b c : ℕ} → a ≤ᵗ b → b <ᵗ c → a <ᵗ c
  ≤<trans {a} {b} {c} p q = ≤ᵗ-trans {k = suc a} {m = suc b} {n = c} p q

  left-less-sum : (a b : ℕ) → 0 <ᵗ b → a <ᵗ a + b
  left-less-sum zero b positive = positive
  left-less-sum (suc a) b positive = left-less-sum a b positive

module Primary (G : AbGroup ℓ) (action : SquareAction G) where
  open AbGroupStr (G .snd) renaming (_+_ to _+G_)
  open Additive G
  open SquareAction action

  square-preserves-zero : (n : ℕ) → Sq n .fst 0g ≡ 0g
  square-preserves-zero n = IsGroupHom.pres1 (Sq n .snd)

  split-forces-top-zero : {m : ℕ} (split : Arithmetic.AdemSplit m)
    (u : G .fst)
    → ((i : ℕ) → 0 <ᵗ i → i <ᵗ m → Sq i .fst u ≡ 0g)
    → Sq m .fst u ≡ 0g
  split-forces-top-zero {m} split u gap =
    sym leading-term
    ∙ sym (sum-only-zero-index (half b) terms other-terms-zero)
    ∙ sym (adem b c adem-bound u)
    ∙ left-zero
    where
    open Arithmetic.AdemSplit split

    b<m : b <ᵗ m
    b<m = subst (b <ᵗ_) sum-equation (left-less-sum b c c-positive)

    c<m : c <ᵗ m
    c<m = subst (c <ᵗ_) (Nat.+-comm c b ∙ sum-equation)
      (left-less-sum c b b-positive)

    terms : ℕ → G .fst
    terms j = scale (choose₂ (c ∸ suc j) (b ∸ (2 · j)))
      (Sq ((b + c) ∸ j) .fst (Sq j .fst u))

    other-terms-zero : (j : ℕ) → 0 <ᵗ j → j <ᵗ suc (half b) → terms j ≡ 0g
    other-terms-zero j positive bound =
      cong (scale (choose₂ (c ∸ suc j) (b ∸ (2 · j))))
        (cong (Sq ((b + c) ∸ j) .fst)
          (gap j positive (≤<trans {a = j} {b = b} {c = m}
            (≤ᵗ-trans {k = j} {m = half b} {n = b} bound (half≤ b)) b<m))
         ∙ square-preserves-zero ((b + c) ∸ j))
      ∙ scale-zero (choose₂ (c ∸ suc j) (b ∸ (2 · j)))

    leading-term : terms 0 ≡ Sq m .fst u
    leading-term = cong (λ z → scale z (Sq (b + c) .fst (Sq 0 .fst u)))
        leading-coefficient
      ∙ cong (Sq (b + c) .fst) (Sq-zero u)
      ∙ cong (λ n → Sq n .fst u) sum-equation

    left-zero : Sq b .fst (Sq c .fst u) ≡ 0g
    left-zero = cong (Sq b .fst) (gap c c-positive c<m)
      ∙ square-preserves-zero b

  -- A nonzero bottom-to-top square on a two-cell gap can occur only
  -- at a power of two. This conclusion is obtained constructively.
  top-square-degree-is-power : (n : ℕ) (u : G .fst)
    → (Sq (suc n) .fst u ≡ 0g → ⊥)
    → ((i : ℕ) → 0 <ᵗ i → i <ᵗ suc n → Sq i .fst u ≡ 0g)
    → Arithmetic.PowerOfTwo (suc n)
  top-square-degree-is-power n u nonzero gap with Arithmetic.classify-positive (suc n) tt
  ... | inl power = power
  ... | inr split = Empty.rec (nonzero (split-forces-top-zero split u gap))
