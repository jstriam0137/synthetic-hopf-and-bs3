{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ColoredBlockComparisonCone where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex using (Cell)
open import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology using (Fits; canonical; degree)
import HopfInvariantOne.Algebra.ColoredOrderedBlockComplex as Blocks
import HopfInvariantOne.Algebra.ColoredOrderedBlockCohomology as Coh
import HopfInvariantOne.Algebra.ColoredBlockDegree as Degree
import HopfInvariantOne.Algebra.ColoredBlockGradedContraction as Graded

module At (V : AbGroup ℓ-zero)
  (twice : ∀ x → AbGroupStr._+_ (V .snd) x x ≡ AbGroupStr.0g (V .snd))
  {m k : ℕ} (p : Fits m k) where
  open AbGroupStr (V .snd) using (0g; _+_; +Assoc; +Comm; +IdL; +IdR)
  open Blocks.At V twice
  open Coh.At V twice
  open Degree.At V twice
  open Graded.At V twice

  Cone = C m k × G
  boundary : Cone → Cone
  boundary (f , v) = (λ x → δ f x + constant v x) , 0g
  homotopy : Cone → Cone
  homotopy (f , v) = H f , f (canonical p)
  add : Cone → Cone → Cone
  add (f , v) (g , w) = (λ x → f x + g x) , v + w

  private
    H-ignores-constant : (f : C m k) (v : G) (x : Cell m k) → H (λ t → f t + constant v t) x ≡ H f x
    H-ignores-constant f v x = H-degree (λ t → f t + constant v t) f x
      (λ y q → cong (f y +_) (constant-supported v y (λ a → snotz (sym q ∙ a))) ∙ +IdR (f y))

  -- A concrete contraction of the cone of the named inclusion on
  -- each graded component. Its second coordinate is canonical read.
  contract-cone : ∀ z → add (boundary (homotopy z)) (homotopy (boundary z)) ≡ z
  contract-cone (f , v) = ΣPathP (funExt first , second)
    where
    first : ∀ x → (δ (H f) x + constant (f (canonical p)) x) + H (λ t → δ f t + constant v t) x ≡ f x
    first x = cong ((δ (H f) x + constant (f (canonical p)) x) +_) (H-ignores-constant (δ f) v x)
      ∙ sym (+Assoc _ _ _) ∙ cong (δ (H f) x +_) (+Comm _ _) ∙ +Assoc _ _ _
      ∙ cong (_+ constant (f (canonical p)) x) (contract f x ∙ cong (f x +_) (normal-form p f x))
      ∙ sym (+Assoc _ _ _) ∙ cong (f x +_) (twice _) ∙ +IdR (f x)
    second : 0g + (δ f (canonical p) + constant v (canonical p)) ≡ v
    second = +IdL _ ∙ cong₂ _+_ (boundary-canonical p f) (constant-canonical p v) ∙ +IdL v
