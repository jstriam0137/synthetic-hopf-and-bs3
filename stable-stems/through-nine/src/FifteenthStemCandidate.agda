{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenthStemCandidate where

-- Closed inhabitation of the integral Toda bracket <120, 2 sigma, sigma>.
-- The two nulls are discharged from existing 240 sigma = 0 and the
-- new checked self-join proof of 2 sigma^2 = 0.
import Cubical.HITs.PropositionalTruncation as PT
import HigherStems.ExistingHopfOrders as Orders
open import HigherStems.Fifteenth public using
  (left; middle; right; representative; Candidate; right-zero; module Bracket)
import HigherStems.Fifteenth as Fifteen

module Closed = Fifteen.WithPeriod (Orders.Primary.σ-period 8)

open Closed public using (left-zero)

exists : PT.∥ Candidate ∥₁
exists = Closed.exists
