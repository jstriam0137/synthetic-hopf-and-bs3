{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NinthStemCandidate where

-- The Hopf orders give a member of ⟨η, 2, 8σ₂⟩ under truncation.
-- MooreToda proves that every member is indecomposable.
-- The η² product in stem eleven is annihilated by two.
import Cubical.HITs.PropositionalTruncation as PT
open import HigherStems.Ninth public
  using (left; middle; right-base; right; representative; Candidate; module Bracket;
    left-zero; η²; η²-postcompose; candidate-product; candidate-product-representative;
    twice-product-representative; twice-candidate-product)
import HigherStems.Ninth as Nine
open import HigherStems.ExistingHopfOrders using (seventh-period)

module Closed = Nine.WithPeriod seventh-period

open Closed public using (right-zero)

exists : PT.∥ Candidate ∥₁
exists = Closed.exists
