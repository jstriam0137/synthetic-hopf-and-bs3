{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FirstSquareAt where

-- Small interface to the coherent squares for specialized calculations.
open import Cubical.Data.Nat using (ℕ)
import FirstSquareCore as S

module At (k : ℕ) where
  Z = S.Z k
  red = S.red k
  null = S.null k
  beta = S.beta k
  first = S.first k
  zero-at = S.zero-at k
  integral = S.integral k
  comparison = S.comparison k
  reads = S.reads k

module Pair (k : ℕ) where
  twice = S.twice k
  on-integral = S.on-integral k
