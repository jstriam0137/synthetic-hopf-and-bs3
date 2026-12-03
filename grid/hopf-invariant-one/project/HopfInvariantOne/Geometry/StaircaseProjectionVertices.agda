{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseProjectionVertices where

-- All diagonal vertices of all finite projections. The earlier module
-- provides the stronger local computation on the complete ambient
-- pushout; this file uses it to iterate the vertex formula.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Sum as Sum
open import Cubical.HITs.Pushout.Base using (inl; inr)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseLayerProjections as Proj
open Proj using (Slot)

module Construction {ℓ : Level} (grid : Stair.Grid ℓ) where
  module P = Proj.Construction grid
  open Stair.Grid grid using (D)

  Vertex : (n i j : ℕ) → Slot n → Pointed ℓ
  Vertex zero i j _ = D i j
  Vertex (suc n) i j (Sum.inl _) = D i (suc (n + j))
  Vertex (suc n) i j (Sum.inr k) = Vertex n (suc i) j k

  inclusion : (n i j : ℕ) (k : Slot n) → Vertex n i j k →∙ P.S.Stair n i j
  inclusion zero i j _ = idfun∙ _
  inclusion (suc n) i j (Sum.inl _) = P.S.first (suc n) i j
  inclusion (suc n) i j (Sum.inr k) = P.S.tail n i j ∘∙ inclusion n (suc i) j k

  expected : (n i j : ℕ) (k r : Slot n)
    → typ (Vertex n i j r) → typ (P.selected n i j k)
  expected zero i j k r x = inr (inr x)
  expected (suc n) i j (Sum.inl _) (Sum.inl _) x = inr (inr x)
  expected (suc n) i j (Sum.inl _) (Sum.inr r) x = inl tt
  expected (suc n) i j (Sum.inr k) (Sum.inl _) x = pt (P.selected n (suc i) j k)
  expected (suc n) i j (Sum.inr k) (Sum.inr r) x = expected n (suc i) j k r x

  computes : (n i j : ℕ) (k r : Slot n) (x : typ (Vertex n i j r))
    → P.layer-projection n i j k .fst (inr (inclusion n i j r .fst x))
      ≡ expected n i j k r x
  computes zero i j tt tt x = P.terminal-ambient i j x
  computes (suc n) i j (Sum.inl tt) (Sum.inl tt) x = P.Next.first-ambient n i j (inl x)
  computes (suc n) i j (Sum.inl tt) (Sum.inr r) x = P.Next.first-ambient n i j
    (inr (inclusion n (suc i) j r .fst x))
  computes (suc n) i j (Sum.inr k) (Sum.inl tt) x = P.Next.tail-ambient n i j k (inl x)
    ∙ P.layer-projection n (suc i) j k .snd
  computes (suc n) i j (Sum.inr k) (Sum.inr r) x = P.Next.tail-ambient n i j k
    (inr (inclusion n (suc i) j r .fst x)) ∙ computes n (suc i) j k r x
