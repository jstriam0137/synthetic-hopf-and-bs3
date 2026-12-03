{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BoundedRowContractionWitness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.BoundedOperationMaps as Maps

module At (w : ℕ) (coeff : ℕ → Type₀) where
  private module O = Maps.At w coeff using (Row; module Row; Map; module Map)
  module Triple (A M D : O.Row) (low : O.Map M A) (high : O.Map D M) where
    record Witness (c : O.Map M M) : Type₀ where
      field
        prior : O.Map A M
        next : O.Map M D
        identity : (r : ℕ) (i : r ≤ w) (x : O.Row.Gr M r .fst) →
          AbGroupStr._+_ (O.Row.Gr M r .snd) (O.Map.at high r i .fst (O.Map.at next r i .fst x))
            (O.Map.at prior r i .fst (O.Map.at low r i .fst x)) ≡ O.Map.at c r i .fst x
