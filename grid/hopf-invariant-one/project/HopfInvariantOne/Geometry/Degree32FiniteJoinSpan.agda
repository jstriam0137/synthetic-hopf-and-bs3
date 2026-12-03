{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree32FiniteJoinSpan where

-- The geometric finite-join rank at n=16, d=32 and the separate
-- projective evaluations of the twelve named reduced classes.
open import Cubical.Data.Nat.Order using (≤-refl)
import HopfInvariantOne.Geometry.BoundedAdmissibleRankTwelve as Rank
import HopfInvariantOne.Algebra.Degree32PolynomialEnumeration as Enumeration
import HopfInvariantOne.Geometry.Degree32OrdinaryTopOrder as Top
import HopfInvariantOne.Geometry.Degree32ProjectiveCoordinate as Coordinate

abstract
  covers : Coordinate.Low.Covers
  covers = Top.spans (Rank.upper 14 31 31 ≤-refl Enumeration.rank-twelve)
