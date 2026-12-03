{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17SelfSmashArrows where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Multiplication using (⋀S∙; isEquiv-⋀S)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
import HopfInvariantOne.Geometry.ConjugatedSphereArrow as Conj

orient : (n m : ℕ) → S₊∙ n ⋀∙ S₊∙ m ≃∙ S₊∙ (n + m)
orient n m = (⋀S∙ n m .fst , isEquiv-⋀S n m) , ⋀S∙ n m .snd

module At (α : S₊∙ 37 →∙ S₊∙ 30) where
  A = S₊∙ 37
  B = S₊∙ 30
  inside = idfun∙ A ⋀→∙ α
  outside = α ⋀→∙ idfun∙ B
  lower : S₊∙ 67 →∙ S₊∙ 60
  lower = Conj.At.forward (orient 37 30) (orient 30 30) outside
  upper : S₊∙ 74 →∙ S₊∙ 67
  upper = Conj.At.forward (orient 37 37) (orient 37 30) inside
  self : S₊∙ 74 →∙ S₊∙ 60
  self = Conj.At.forward (orient 37 37) (orient 30 30) (α ⋀→∙ α)
  private
    join : outside ∘∙ inside ≡ (α ⋀→∙ α)
    join = sym (⋀→∙-comp (idfun∙ A) α α (idfun∙ B)) ∙ cong₂ _⋀→∙_ (∘∙-idˡ α) (∘∙-idʳ α)
  abstract
    compose : lower ∘∙ upper ≡ self
    compose = Conj.Twice.compose (orient 37 37) (orient 37 30) (orient 30 30) inside outside
      ∙ cong (λ k → Conj.At.forward (orient 37 37) (orient 30 30) k) join
