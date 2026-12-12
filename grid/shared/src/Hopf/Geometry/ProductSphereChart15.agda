{-# OPTIONS --safe --cubical #-}
module Hopf.Geometry.ProductSphereChart15 where

-- Concrete product-of-spheres chart on the literal pair-cell poset.
-- Full rectangular rooms use stage17; the actual boundary product drops
-- to stage15 by its smaller rank bound.  No cochain reindexing is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.List using (length)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊)
open import Hopf.Geometry.GridCells using (rank)
open import Hopf.Geometry.GridBoundary using (Boundary; boundary-rank)
open import Hopf.Geometry.WallSuspensionModel
open import Hopf.Cochains.SuspensionDescent using (constantFunction)
import Hopf.Geometry.ProductBoxSections17 as Boxes
import Hopf.Geometry.DoubleWallSections17 as DoubleWalls
import Hopf.Cochains.BoundedRegionEquivalence as RegionEquivalence
import Hopf.Cochains.BoundedStageStability as Stability
import Hopf.Cochains.BoundedCochains as Core

module Construction (N m n : ℕ) (positiveN : 0 O.< N)
  (ambientBound : suc m + suc n O.< 17)
  (boundaryBound : m + n O.< 15) where

  module B = Boxes.Construction N (suc m) (suc n) positiveN
  module P = B.P
  module G = P.G
  module A = G.A
  module W = G.W
  module C = Core.Construction G.PairCell P.PairProper G.PairFace fst P.pair-rank
  module R = RegionEquivalence.Construction G.PairCell P.PairProper G.PairFace fst P.pair-rank
  module Drop = Stability.Construction G.PairCell P.PairProper G.PairFace fst
    P.pair-face-refl P.pair-rank

  ValidInput : G.PairCell → Type₀
  ValidInput p = Boundary (fst p) × Boundary (snd p)

  validRank : (p : G.PairCell) → ValidInput p → P.pair-rank p O.< 15
  validRank p valid = O.≤<-trans
    (O.≤-+-≤ (O.pred-≤-pred (boundary-rank (fst p) (fst valid)))
      (O.pred-≤-pred (boundary-rank (snd p) (snd valid)))) boundaryBound

  leftDomain : Iso (WallSphere (length G.left-walls)) (S₊ m)
  leftDomain = compIso
    (equivToIso (pathToEquiv (cong WallSphere
      (A.coordinate-wall-count (suc m) fst (λ h → fst h))))) (wallSphereIso m)

  rightDomain : Iso (WallSphere (length G.right-walls)) (S₊ n)
  rightDomain = compIso
    (equivToIso (pathToEquiv (cong WallSphere
      (A.coordinate-wall-count (suc n) snd (λ h → snd h))))) (wallSphereIso n)

  pairDomain : Iso (WallSphere (length G.left-walls) × WallSphere (length G.right-walls))
    (S₊ m × S₊ n)
  Iso.fun pairDomain p = Iso.fun leftDomain (fst p) , Iso.fun rightDomain (snd p)
  Iso.inv pairDomain p = Iso.inv leftDomain (fst p) , Iso.inv rightDomain (snd p)
  Iso.sec pairDomain p i = Iso.sec leftDomain (fst p) i , Iso.sec rightDomain (snd p) i
  Iso.ret pairDomain p i = Iso.ret leftDomain (fst p) i , Iso.ret rightDomain (snd p) i

  module Target (X : Type₀) where

    module T = DoubleWalls.Construction.Target G.PairCell P.PairProper G.PairFace fst
      P.pair-face-refl P.pair-rank X
    module D = T.Double G.left-walls G.right-walls
      (B.Target.iteratedProductSolid X ambientBound)
    module E = R.Regions ValidInput (W.holds G.product-walls)
      (W.prop G.product-boundary) (W.prop G.product-walls)
      G.boundary-to-product-walls G.product-walls-to-boundary X
    module Stage = Drop.Target ValidInput X

    productChart17 : (S₊ m × S₊ n → X) ≃ C.Cochain17 ValidInput X
    productChart17 = compEquiv (isoToEquiv (precomposeIso pairDomain))
      (compEquiv D.doubleChart E.restrictionEquiv17)

    productChart15 : (S₊ m × S₊ n → X) ≃ C.Cochain15 ValidInput X
    productChart15 = compEquiv productChart17 (Stage.drop17to15Equiv validRank)
