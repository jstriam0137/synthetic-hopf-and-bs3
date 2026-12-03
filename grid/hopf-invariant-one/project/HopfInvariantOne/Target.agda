{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Target where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sum using (_⊎_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT

AllowedDimension : ℕ → Type
AllowedDimension n = PT.∥ (n ≡ 0) ⊎ ((n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7))) ∥₁

isPropAllowedDimension : (n : ℕ) → isProp (AllowedDimension n)
isPropAllowedDimension n = PT.squash₁

-- A type declaration, not a proof of this type. In particular this file
-- does not redefine either sphere or H-space to contain the conclusion.
HopfInvariantOneStatement : Type
HopfInvariantOneStatement = (n : ℕ) → HSpace (S₊∙ n) → AllowedDimension n
