{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalDiagonalOverlaps where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; suc-≤-suc; ≤-suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.SmashStaircaseCohomology as Stair
import HopfInvariantOne.Continuation.CanonicalSmashGhosts as Ghost
import HopfInvariantOne.Continuation.CanonicalOverlapBound as Bound
open import HopfInvariantOne.Continuation.SuppliedStageFiniteness using (remaining)
open import HopfInvariantOne.Continuation.CanonicalStageView using (conservation)

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (s : Canonical.Factor.Continuation b w fits) (t : Canonical.Factor.Continuation c w fits′) where
  private
    module F = Canonical.Factor.On b w fits s using (X; step)
    module G = Canonical.Factor.On c w fits′ t using (X; step)
    module D (d : ℕ) = Stair.At F.X G.X F.step G.step d using (Overlaps)
    module K = Ghost.At b c w fits fits′ s t using (module AtPair)
  overlaps : (n i j d r : ℕ) → r ≤ w → n + (i + j) ≤ 5 →
    suc d + (n + (i + j)) ≡ (7 + b) + ((7 + c) + r) → D.Overlaps d n i j
  overlaps zero i j d r within depth grade = tt
  overlaps (suc n) i j d r within depth grade = K.AtPair.kills row col right-depth d
    (Bound.level b c w n i j (remaining 6 row) (remaining 6 col) d r within
      (conservation 6 row (≤-suc left-depth)) (conservation 6 col (≤-suc right-range)) grade)
    , overlaps n row j d r within (subst (_≤ 5) tail depth) (cong (suc d +_) (sym tail) ∙ grade)
    where
    row = suc i
    col = suc (n + j)
    sum-left : (n + j) + row ≡ suc n + (i + j)
    sum-left = solveℕ!
    sum-right : i + col ≡ suc n + (i + j)
    sum-right = solveℕ!
    left-depth : row ≤ 5
    left-depth = ≤-trans ((n + j) , sum-left) depth
    right-range : col ≤ 5
    right-range = ≤-trans (i , sum-right) depth
    right-depth : col < 6
    right-depth = suc-≤-suc right-range
    tail : suc n + (i + j) ≡ n + (row + j)
    tail = solveℕ!
