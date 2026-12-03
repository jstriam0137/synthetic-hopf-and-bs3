{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.SphericalDimensionReadback where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.Sum.Base using (_⊎_; _⊎?_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary.Base using (yes; no)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Target using (AllowedDimension)

Listed : ℕ → Type₀
Listed n = (n ≡ 0) ⊎ ((n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7)))

-- Each equality is decidable for natural numbers. The negative branch
-- eliminates the truncation only into the empty proposition.
read : (n : ℕ) → AllowedDimension n → Listed n
read n allowed with discreteℕ n 0 ⊎? (discreteℕ n 1 ⊎? (discreteℕ n 3 ⊎? discreteℕ n 7))
... | yes positive = positive
... | no absent = Empty.rec (PT.rec Empty.isProp⊥ absent allowed)
