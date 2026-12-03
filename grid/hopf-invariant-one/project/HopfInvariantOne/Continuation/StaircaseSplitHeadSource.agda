{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseSplitHeadSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to first)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (suspFun)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircaseLayers as Layers
import HopfInvariantOne.Continuation.WedgeHeadInverse as Wedge
import HopfInvariantOne.Geometry.CofiberCounit as C₀
import HopfInvariantOne.Continuation.SplitHeadWedgeConnecting as Head

module At {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) where
  module L = Layers.Construction grid
  module D = L.V
  module S = D.S
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  r = suc (n + j)
  module H = Head.At (h i (suc r)) (h i r) (S.first n (suc i) j ∘∙ v (suc i) (n + j))
    (v (suc i) r) (v i r) (D.step n (suc i) j) (S.first (suc n) (suc i) j)
    (sym (square i r)) (D.step-first n (suc i) j)
    (L.WedgeLayers n (suc i) j) (L.equivalence n (suc i) j)
  open H public using (enter; connects; named-entry; entry-computes)
