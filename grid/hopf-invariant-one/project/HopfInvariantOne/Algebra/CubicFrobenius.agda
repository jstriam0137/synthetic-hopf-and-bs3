{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.CubicFrobenius where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring.Properties
open import Cubical.Tactics.CommRingSolver

twoPower : ℕ → ℕ
twoPower zero = 1
twoPower (suc n) = twoPower n +ℕ twoPower n

module Powers {ℓ : Level} (R : CommRing ℓ) where
  open CommRingStr (R .snd)
  open Exponentiation R

  frobenius : ℕ → R .fst → R .fst
  frobenius zero a = a
  frobenius (suc n) a = frobenius n a · frobenius n a

  frobenius-is-power : (n : ℕ) (a : R .fst)
    → frobenius n a ≡ a ^ twoPower n
  frobenius-is-power zero a = sym (·IdR a)
  frobenius-is-power (suc n) a =
    cong₂ _·_ (frobenius-is-power n a) (frobenius-is-power n a)
    ∙ ·-of-^-is-^-of-+ a (twoPower n) (twoPower n)

  frobenius-multiplicative : (n : ℕ) (a b : R .fst)
    → frobenius n (a · b) ≡ frobenius n a · frobenius n b
  frobenius-multiplicative zero a b = refl
  frobenius-multiplicative (suc n) a b =
    cong₂ _·_ (frobenius-multiplicative n a b) (frobenius-multiplicative n a b)
    ∙ rearrange (frobenius n a) (frobenius n b)
    where
    rearrange : (u v : R .fst) → (u · v) · (u · v) ≡ (u · u) · (v · v)
    rearrange u v = solve! R

  frobenius-one : (n : ℕ) → frobenius n 1r ≡ 1r
  frobenius-one zero = refl
  frobenius-one (suc n) = cong₂ _·_ (frobenius-one n) (frobenius-one n) ∙ ·IdR 1r

module HomPowers {ℓ ℓ′ : Level} {R : CommRing ℓ} {S : CommRing ℓ′}
  (f : CommRingHom R S) where
  private
    module A = Powers R
    module B = Powers S
    module Sg = CommRingStr (S .snd)
    module fh = IsCommRingHom (f .snd)

  preserves-frobenius : (n : ℕ) (a : R .fst)
    → f .fst (A.frobenius n a) ≡ B.frobenius n (f .fst a)
  preserves-frobenius zero a = refl
  preserves-frobenius (suc n) a =
    fh.pres· (A.frobenius n a) (A.frobenius n a)
    ∙ cong₂ Sg._·_ (preserves-frobenius n a) (preserves-frobenius n a)

module CharacteristicTwo {ℓ : Level} (R : CommRing ℓ)
  (two-zero : CommRingStr._+_ (R .snd)
    (CommRingStr.1r (R .snd)) (CommRingStr.1r (R .snd))
      ≡ CommRingStr.0r (R .snd)) where
  open CommRingStr (R .snd)
  open RingTheory (CommRing→Ring R)
  open Powers R public

  double-zero : (a : R .fst) → a + a ≡ 0r
  double-zero a = factor ∙ cong (_· a) two-zero ∙ 0LeftAnnihilates a
    where
    factor : a + a ≡ (1r + 1r) · a
    factor = solve! R

  square-additive : (a b : R .fst)
    → (a + b) · (a + b) ≡ (a · a) + (b · b)
  square-additive a b = expand
    ∙ cong (((a · a) + (b · b)) +_) (double-zero (a · b))
    ∙ +IdR ((a · a) + (b · b))
    where
    expand : (a + b) · (a + b)
      ≡ ((a · a) + (b · b)) + ((a · b) + (a · b))
    expand = solve! R

  frobenius-additive : (n : ℕ) (a b : R .fst)
    → frobenius n (a + b) ≡ frobenius n a + frobenius n b
  frobenius-additive zero a b = refl
  frobenius-additive (suc n) a b =
    cong₂ _·_ (frobenius-additive n a b) (frobenius-additive n a b)
    ∙ square-additive (frobenius n a) (frobenius n b)

  frobeniusHom : (n : ℕ) → CommRingHom R R
  frobeniusHom n = frobenius n , makeIsCommRingHom
    (frobenius-one n) (frobenius-additive n) (frobenius-multiplicative n)

  cancel-middle-pair : (a b c : R .fst) → (a + b) + (b + c) ≡ a + c
  cancel-middle-pair a b c = rearrange
    ∙ cong ((a + c) +_) (double-zero b) ∙ +IdR (a + c)
    where
    rearrange : (a + b) + (b + c) ≡ (a + c) + (b + b)
    rearrange = solve! R

  paired-sum-zero : (a b c d e f : R .fst)
    → ((a + b) + c) + ((a + d) + e)
      + ((b + d) + f) + ((c + e) + f) ≡ 0r
  paired-sum-zero a b c d e f = rearrange ∙ double-zero (a + b + c + d + e + f)
    where
    rearrange : ((a + b) + c) + ((a + d) + e)
      + ((b + d) + f) + ((c + e) + f)
      ≡ (a + b + c + d + e + f) + (a + b + c + d + e + f)
    rearrange = solve! R

  -- The exact three-term source certificate of the supplied addendum.
  -- This expression is in two ordered tensor slots. Its arguments are
  -- x,y in the first slot and X,Y in the second slot.
  cubic-source-expression : (x y X Y : R .fst) → R .fst
  cubic-source-expression x y X Y =
    (y · Y) + ((x · x) · (X · Y)) + ((y · (x · x)) · X)

  -- Algebraic expansion used by the actual polynomial substitutions in
  -- CubicBoundary. Each variable carries its own tensor-slot index.
  cubic-expansion : (x₁ y₁ x₂ y₂ x₃ y₃ : R .fst)
    → cubic-source-expression x₂ y₂ x₃ y₃
      + cubic-source-expression (x₁ + x₂) (y₁ + (x₁ · x₁) · x₂ + y₂) x₃ y₃
      + cubic-source-expression x₁ y₁ (x₂ + x₃) (y₂ + (x₂ · x₂) · x₃ + y₃)
      + cubic-source-expression x₁ y₁ x₂ y₂
      ≡ ((x₁ · x₁) · (x₂ · x₂) · (x₃ · x₃))
        + (((x₁ · x₁) · (x₁ · x₁)) · x₂ · x₃)
  cubic-expansion x₁ y₁ x₂ y₂ x₃ y₃ = rearrange
    ∙ cong (target +_) (double-zero duplicated)
    ∙ +IdR target
    where
    target = ((x₁ · x₁) · (x₂ · x₂) · (x₃ · x₃))
      + (((x₁ · x₁) · (x₁ · x₁)) · x₂ · x₃)

    duplicated =
      ((x₁ · x₁) · (x₂ · x₂) · x₃) · (x₁ + x₂)
      + (((x₁ · x₁) · (x₂ + x₃)) + (x₁ · x₂ · x₃) + ((x₂ · x₂) · x₃))
        · (y₁ + y₂ + y₃)
      + (y₁ · y₂) + (y₁ · y₃) + (y₂ · y₃)

    rearrange : cubic-source-expression x₂ y₂ x₃ y₃
      + cubic-source-expression (x₁ + x₂) (y₁ + (x₁ · x₁) · x₂ + y₂) x₃ y₃
      + cubic-source-expression x₁ y₁ (x₂ + x₃) (y₂ + (x₂ · x₂) · x₃ + y₃)
      + cubic-source-expression x₁ y₁ x₂ y₂
      ≡ target + (duplicated + duplicated)
    rearrange = solve! R
