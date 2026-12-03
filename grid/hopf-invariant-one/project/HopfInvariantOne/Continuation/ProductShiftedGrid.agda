{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductShiftedGrid where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Vert

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  open Stair.Grid grid renaming (horizontal to h; vertical to v)
  shifted : Stair.Grid ℓ
  shifted .Stair.Grid.D i j = D i (suc j)
  shifted .Stair.Grid.horizontal i j = h i (suc j)
  shifted .Stair.Grid.vertical i j = v i (suc j)
  shifted .Stair.Grid.square i j = square i (suc j)
  module S = Stair.Construction grid
  module T = Stair.Construction shifted
  module V = Vert.Construction grid
  module W = Vert.Construction shifted
  mutual
    enter : (n i j : ℕ) → typ (T.Stair n i j) → typ (S.Stair (suc n) i j)
    enter zero i j x = inl x
    enter (suc n) i j (inl b) = inl b
    enter (suc n) i j (inr c) = inr (enter n (suc i) j c)
    enter (suc n) i j (push x t) = edge n i j x t

    edge : (n i j : ℕ) (x : typ (D (suc i) (suc (suc (n + j)))))
      → Path (typ (S.Stair (suc (suc n)) i j)) (inl (h i (suc (suc (n + j))) .fst x))
        (inr (enter n (suc i) j (T.first n (suc i) j .fst (v (suc i) (suc (n + j)) .fst x))))
    edge zero i j x = push x
    edge (suc n) i j x = push x

  insert : (n i j : ℕ) → T.Stair n i j →∙ S.Stair (suc n) i j
  insert n i j .fst = enter n i j
  insert 0 i j .snd = refl
  insert (suc n) i j .snd = refl
