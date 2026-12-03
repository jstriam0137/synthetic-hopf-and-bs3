{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalStaircaseConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; zero-≤; suc-≤-suc; ≤-+ˡ; ≤-+-≤; ≤-+-cancelʳ)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
open import HopfInvariantOne.Serre.SmashConnected using (smash-connected; connected-down)
open import HopfInvariantOne.Continuation.SuppliedStageFiniteness using (remaining)
import HopfInvariantOne.Continuation.CanonicalStageFiniteness as Finite
import HopfInvariantOne.Continuation.ConnectedReducedRestriction as Red
import HopfInvariantOne.Continuation.StaircaseConnectivityRange as Range
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.SmashStaircase as Smash
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Vertical

private
  rearrange : (b c i j v w : ℕ) →
    suc (b + c) + ((i + v) + (j + w)) ≡ suc ((v + b) + (w + c)) + (i + j)
  rearrange b c i j v w = solveℕ!

  capacity : (h i : ℕ) → h ≤ i + remaining h i
  capacity zero i = zero-≤
  capacity (suc h) zero = ≤-refl
  capacity (suc h) (suc i) = suc-≤-suc (capacity h i)

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (s : Canonical.Factor.Continuation b w fits) (t : Canonical.Factor.Continuation c w fits′) where
  private
    module F = Canonical.Factor.On b w fits s using (X; step)
    module G = Canonical.Factor.On c w fits′ t using (X; step)
    module CF = Finite.At b w fits s using (connected)
    module CG = Finite.At c w fits′ t using (connected)
    grid = Smash.smashGrid F.X G.X F.step G.step
    module S = Stair.Construction grid using (Stair)
    module V = Vertical.Construction grid using (step)
    cap = (13 + b) + c
    vertex : (i j d : ℕ) → d + (i + j) ≤ cap →
      isConnected (2 + d) (typ (F.X i ⋀∙ G.X j))
    vertex i j d bound = connected-down (2 + d) (suc (suc n + suc m)) (subst ((2 + d) ≤_) shift
      (suc-≤-suc (suc-≤-suc actual))) (smash-connected (F.X i) (G.X j) n m (CF.connected i) (CG.connected j))
      where
      n = remaining 6 i + b
      m = remaining 6 j + c
      left : suc (b + c) + (6 + 6) ≡ cap
      left = solveℕ!
      right : suc (b + c) + ((i + remaining 6 i) + (j + remaining 6 j)) ≡ suc (n + m) + (i + j)
      right = rearrange b c i j (remaining 6 i) (remaining 6 j)
      total : cap ≤ suc (n + m) + (i + j)
      total = subst2 _≤_ left right (≤-+ˡ {k = suc (b + c)} (≤-+-≤ (capacity 6 i) (capacity 6 j)))
      actual : d ≤ suc (n + m)
      actual = ≤-+-cancelʳ {k = i + j} (≤-trans bound total)
      shift : 2 + suc (n + m) ≡ suc (suc n + suc m)
      shift = cong (λ z → suc (suc z)) (sym (Cubical.Data.Nat.+-suc n m))
  abstract
    connected : (h i j d : ℕ) → d + (h + (i + j)) ≤ cap → isConnected (2 + d) (typ (S.Stair h i j))
    connected = Range.At.With.connected grid cap vertex

    low : (h i j d : ℕ) → d + (h + (i + j)) ≤ cap → Kills (V.step h i j) d
    low h i j d bound = Red.At.restriction (S.Stair h i j) ℤ/2 d (connected h i j d bound) (V.step h i j)
