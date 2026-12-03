{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex as Blocks

data Fits : ℕ → ℕ → Type₀ where
  none : ∀ {m} → Fits m zero
  next : ∀ {m k} → Fits m k → Fits (suc m) (suc k)

unused : (m : ℕ) → Cell m zero
unused zero = no-colors
unused (suc m) = skip (unused m)
unused-unique : ∀ {m} (x : Cell m zero) → unused m ≡ x
unused-unique no-colors = refl
unused-unique (skip x) = cong skip (unused-unique x)

canonical : ∀ {m k} → Fits m k → Cell m k
canonical (none {m}) = unused m
canonical (next p) = end (canonical p)

-- Degree relative to the all-singleton rows. A 'more' constructor
-- counts one selected vertex beyond the one required for each block.
degree : ∀ {m k} → Cell m k → ℕ
degree no-colors = zero
degree (skip x) = degree x
degree (end x) = degree x
degree (more x) = suc (degree x)

module At (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +IdR)
  open Blocks.At V twice

  constant : ∀ {m k} → G → C m k
  constant v no-colors = v
  constant v (skip x) = constant v x
  constant v (end x) = constant v x
  constant v (more x) = 0g

  private
    erase-constant : ∀ {m k} v (x : Cell m (suc k)) → erase (constant v) x ≡ constant v x
    erase-constant v (skip x) = erase-constant v x
    erase-constant v (end x) = refl
    erase-constant v (more x) = refl
    extend-constant : ∀ {m k} v (x : Cell (suc m) (suc k)) → extend (constant v) x ≡ constant v x
    extend-constant v (skip x) = erase-constant v x
    extend-constant v (end x) = refl
    extend-constant v (more x) = refl
    constant-unused : ∀ v m → constant v (unused m) ≡ v
    constant-unused v zero = refl
    constant-unused v (suc m) = constant-unused v m
    zero-δ : ∀ {m k} (x : Cell m k) → δ (λ _ → 0g) x ≡ 0g
    zero-δ no-colors = refl
    zero-δ (skip x) = zero-δ x
    zero-δ (end x) = zero-δ x
    zero-δ (more x) = +IdL _ ∙ cong₂ _+_ (zero-δ x) (erase-zero x) ∙ +IdL 0g
      where
      erase-zero : ∀ {m k} (t : Cell m (suc k)) → erase (λ _ → 0g) t ≡ 0g
      erase-zero (skip t) = erase-zero t
      erase-zero (end t) = refl
      erase-zero (more t) = refl

  normal-form : ∀ {m k} (p : Fits m k) (f : C m k) x → normal f x ≡ constant (f (canonical p)) x
  normal-form (none {m}) f x = sym (cong f (unused-unique x))
    ∙ sym (constant-unused (f (unused m)) m)
    ∙ cong (constant (f (unused m))) (unused-unique x)
  normal-form (next p) f x = cong (λ u → extend u x) (funExt (normal-form p (sample f)))
    ∙ extend-constant (f (end (canonical p))) x

  constant-canonical : ∀ {m k} (p : Fits m k) v → constant v (canonical p) ≡ v
  constant-canonical (none {m}) v = constant-unused v m
  constant-canonical (next p) v = constant-canonical p v

  cocycle-constant : ∀ {m k} v (x : Cell m k) → δ (constant v) x ≡ 0g
  cocycle-constant v no-colors = refl
  cocycle-constant v (skip x) = cocycle-constant v x
  cocycle-constant v (end x) = cocycle-constant v x
  cocycle-constant v (more x) = cong (constant v x +_) (cong₂ _+_ (zero-δ x) (erase-constant v x)
    ∙ +IdL (constant v x)) ∙ twice (constant v x)

  boundary-canonical : ∀ {m k} (p : Fits m k) (f : C m k) → δ f (canonical p) ≡ 0g
  boundary-canonical (none {zero}) f = refl
  boundary-canonical (none {suc m}) f = boundary-canonical (none {m}) (λ t → f (skip t))
  boundary-canonical (next p) f = boundary-canonical p (sample f)

  -- Every cocycle differs from its canonical coordinate by an explicit
  -- coboundary. Evaluation kills boundaries and is split by constant.
  cycle-representative : ∀ {m k} (p : Fits m k) (f : C m k)
    → (∀ x → δ f x ≡ 0g) → ∀ x → δ (H f) x ≡ f x + constant (f (canonical p)) x
  cycle-representative p f closed x = sym (+IdR _)
    ∙ cong (δ (H f) x +_) (sym (zero-H x) ∙ cong (λ g → H g x) (sym (funExt closed)))
    ∙ contract f x ∙ cong (f x +_) (normal-form p f x)
