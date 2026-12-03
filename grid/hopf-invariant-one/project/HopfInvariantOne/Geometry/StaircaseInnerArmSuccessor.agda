{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseInnerArmSuccessor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseLayerProjections as Proj
import HopfInvariantOne.Geometry.StaircaseProjectionVertices as Vert
import HopfInvariantOne.Geometry.StaircaseLatchingArrow as Arrow
import HopfInvariantOne.Geometry.StaircaseInnerIncident as Inner

module At {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) where
  open Stair.Grid grid using (vertical)
  r = suc (n + j)
  s = suc (suc n)
  module P = Proj.Construction grid using (selected; layer-projection)
  module V = Vert.Construction grid using (computes)
  module L = Arrow.Face grid s i j (left tt) using (L; inclusion)
  k : Proj.Slot s
  k = right (left tt)
  Middle = cofib (vertical (suc i) r .fst)
  Target = typ (P.selected s i j k)
  enter : Middle → Target
  enter = inr
  collapse : typ L.L → Middle
  collapse (inl x) = inl tt
  collapse (inr y) = inr y
  collapse (push x t) = push x t

  private
    cap : Path Target (inl tt) (enter (inl tt))
    cap = push (inl tt)
    form : typ L.L → Target
    form (inl x) = inl tt
    form (inr y) = enter (inr y)
    form (push x t) = (cap ∙ cong enter (push x)) t
    actual : (x : typ L.L) → P.layer-projection s i j k .fst (inr (L.inclusion .fst x)) ≡ form x
    actual (inl x) = V.computes s i j k (left tt) x
    actual (inr y) = V.computes s i j k k y
    actual (push x t) u = Inner.At.fixed grid n i j x u t

    shift : (x : typ L.L) → form x ≡ enter (collapse x)
    shift (inl x) = cap
    shift (inr y) = refl
    shift (push x t) u = compPath-filler' cap (cong enter (push x)) (~ u) t

  projection : (x : typ L.L) → P.layer-projection s i j k .fst (inr (L.inclusion .fst x)) ≡ enter (collapse x)
  projection x = actual x ∙ shift x
