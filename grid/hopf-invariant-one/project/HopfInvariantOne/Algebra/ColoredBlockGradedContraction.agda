{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredBlockGradedContraction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (znots; snotz; injSuc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell; no-colors; skip; end; more)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology using (Fits; none; next; unused; canonical; degree)
import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex as Blocks
import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology as Coh
import HopfInvariantOne.Algebra.ColoredBlockDegree as Graded

unused-degree : ∀ m → degree (unused m) ≡ zero
unused-degree zero = refl
unused-degree (suc m) = unused-degree m
canonical-degree : ∀ {m k} (p : Fits m k) → degree (canonical p) ≡ zero
canonical-degree (none {m}) = unused-degree m
canonical-degree (next p) = canonical-degree p

module At (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd)) where
  open AbGroupStr (V .snd) using (0g; _+_; +IdL; +IdR; +Assoc)
  open Blocks.At V twice
  open Coh.At V twice
  open Graded.At V twice
  Supported : ∀ {m k} → ℕ → C m k → Type₀
  Supported q f = ∀ x → (degree x ≡ q → ⊥) → f x ≡ 0g

  private
    constant-zero : ∀ {m k} (x : Cell m k) → constant 0g x ≡ 0g
    constant-zero no-colors = refl
    constant-zero (skip x) = constant-zero x
    constant-zero (end x) = constant-zero x
    constant-zero (more x) = refl
    zero-boundary : ∀ {m k} (x : Cell m k) → δ (λ _ → 0g) x ≡ 0g
    zero-boundary x = δ-degree (λ _ → 0g) (constant 0g) x
      (λ t eq → sym (constant-zero t)) ∙ cocycle-constant 0g x

  constant-supported : ∀ {m k} v → Supported {m} {k} zero (constant v)
  constant-supported v no-colors neq = rec (neq refl)
  constant-supported v (skip x) neq = constant-supported v x neq
  constant-supported v (end x) neq = constant-supported v x neq
  constant-supported v (more x) neq = refl

  -- Positive-degree cocycles are coboundaries of cochains supported
  -- precisely in the preceding degree.
  positive-primitive : ∀ {m k} (p : Fits m k) q (f : C m k)
    → Supported (suc q) f → (∀ x → δ f x ≡ 0g)
    → Σ[ g ∈ C m k ] Supported q g × ((x : Cell m k) → δ g x ≡ f x)
  positive-primitive p q f homogeneous closed = H f , supp , fills
    where
    supp : Supported q (H f)
    supp x neq = H-degree f (λ _ → 0g) x
      (λ y eq → homogeneous y (λ h → neq (injSuc (sym eq ∙ h)))) ∙ zero-H x
    value : f (canonical p) ≡ 0g
    value = homogeneous (canonical p) (λ e → znots (sym (canonical-degree p) ∙ e))
    fills : ∀ x → δ (H f) x ≡ f x
    fills x = cycle-representative p f closed x
      ∙ cong (f x +_) (cong (λ v → constant v x) value ∙ constant-zero x) ∙ +IdR (f x)

  -- A degree-zero cocycle itself is the constant representative.
  zero-class : ∀ {m k} (p : Fits m k) (f : C m k)
    → Supported zero f → (∀ x → δ f x ≡ 0g) → ∀ x → f x ≡ constant (f (canonical p)) x
  zero-class p f homogeneous closed x = sym (+IdR (f x)) ∙ cong (f x +_) (sym eq)
    ∙ +Assoc _ _ _ ∙ cong (_+ constant (f (canonical p)) x) (twice (f x)) ∙ +IdL _
    where
    h-zero : ∀ y → H f y ≡ 0g
    h-zero y = H-degree f (λ _ → 0g) y
      (λ t e → homogeneous t (λ a → snotz (sym e ∙ a))) ∙ zero-H y
    eq : f x + constant (f (canonical p)) x ≡ 0g
    eq = sym (cycle-representative p f closed x) ∙ cong (λ u → δ u x) (funExt h-zero) ∙ zero-boundary x
