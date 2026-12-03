{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.ComputableCartesianSlot where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
open import HopfInvariantOne.Continuation.ComputableSlotIndices using (cast)

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) where
  private module Q = Slot.At F G f g
  private
    Ar : ℕ → ℕ → ℕ → Type₀
    Ar i j k = Q.CF i ⋀∙ Q.CG j →∙ Q.layer k 0 0
  one : (p : ℕ) → Ar p 1 (suc p)
  one p = cast (Ar p 1) (p + 1) (suc p) (+-suc p 0 ∙ cong suc (+-zero p))
    (cast (λ i → Ar i 1 (p + 1)) (Slot.advance p 0) p (Slot.advance-add p 0) (Q.raw p 1 0 0))
