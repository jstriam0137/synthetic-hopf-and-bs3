{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.WangNormalizedBarComponents where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; inducedHom⨂)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as B
import HopfInvariantOne.Geometry.NormalizedFreeBarDiagonal as F
import HopfInvariantOne.Geometry.NormalizedBarWordCut as W

module In (range : G.Cutoffs) (i j : ℕ) where
  private
    module One = W.In.Depth range 1 using (first; second; third; fourth)
    module Two = W.In.Depth range 2 using (first; third)
    module Three = W.In.Depth range 3 using (first; second)
    module Four = W.In.Depth range 4 using (first)
    module D = F.In range using (module Component)
    module S = B.In range (i + j) using (free-leading; differential)
    module L = B.In range i using (free-leading; differential)
    module R = B.In range j using (free-leading; differential)
  Row : ℕ → ℕ → AbGroup ℓ-zero
  Row p q = L.free-leading p ⨂ R.free-leading q
  module Input = D.Component 1 1 One.first i j using (diagonal; on-unit; on-positive)
  module Left = D.Component 3 1 One.third i j using (diagonal; on-unit; on-positive)
  module Right = D.Component 1 3 Three.first i j using (diagonal; on-unit; on-positive)
  private
    module TwoOne = D.Component 2 1 One.second i j using (diagonal)
    module OneTwo = D.Component 1 2 Two.first i j using (diagonal)
    module FourOne = D.Component 4 1 One.fourth i j using (diagonal)
    module ThreeTwo = D.Component 3 2 Two.third i j using (diagonal)
    module TwoThree = D.Component 2 3 Three.second i j using (diagonal)
    module OneFour = D.Component 1 4 Four.first i j using (diagonal)
    module Boundary (p q n : ℕ) (here : AbGroupHom (S.free-leading n) (Row p q))
      (l : AbGroupHom (S.free-leading (suc n)) (Row (suc p) q))
      (r : AbGroupHom (S.free-leading (suc n)) (Row p (suc q))) where
      after : AbGroupHom (S.free-leading (suc n)) (Row p q)
      after = compGroupHom (S.differential n) here
      before : AbGroupHom (S.free-leading (suc n)) (Row p q)
      before = addGroupHom (S.free-leading (suc n)) (Row p q)
        (compGroupHom l (inducedHom⨂ (L.differential p) idGroupHom))
        (compGroupHom r (inducedHom⨂ idGroupHom (R.differential q)))
  -- These are the actual two maps of each chain square. The equality of
  -- the two composites is a separate boundary theorem.
  module InputBoundary = Boundary 1 1 2 Input.diagonal TwoOne.diagonal OneTwo.diagonal using (before; after)
  module LeftBoundary = Boundary 3 1 4 Left.diagonal FourOne.diagonal ThreeTwo.diagonal using (before; after)
  module RightBoundary = Boundary 1 3 4 Right.diagonal TwoThree.diagonal OneFour.diagonal using (before; after)
