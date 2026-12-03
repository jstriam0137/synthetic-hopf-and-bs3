{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseTopTailReadout where
-- Paste the top glue of the outer staircase to an *already based*
-- inner cone face. Both output paths are the common vertex tracks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inl; inr; cofib)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.StaircaseLayerProjections as LP
import HopfInvariantOne.Geometry.RelativeVertexNormalization as Rel

module At {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) (x : typ (Stair.Grid.D grid (suc i) (suc (n + j)))) where
  module G = Edge.At grid
  module A = G.A
  module V = G.V
  module P = G.P
  module N = P.Next n i j
  module E = G.Edge (suc n) i j (left tt) x
  private
    Z = cofib (P.V.step n (suc i) j .fst)
  inc = V.inclusion n (suc i) j (Edge.firstSlot n)
  arg = G.b (suc n) i j (left tt) x
  inner : Path Z (inl tt) (inr (inc .fst arg))
  inner = cong N.Q.right-ambient E.path

  module AtSlot (k : LP.Slot n) where
    module T = E.SlotAt (right k)
    prev = P.layer-projection n (suc i) j k
    end = V.computes n (suc i) j k (Edge.firstSlot n) arg
    a = N.tail-ambient k (E.path i0)
    b = N.tail-ambient k (E.path i1)
    outer : PathP (λ t → a t ≡ b t) (cong T.m E.path) (cong (prev .fst) inner)
    outer t s = N.tail-ambient k (E.path s) t
    finish : (p : Path Z (inl tt) (inr (inc .fst arg))) → inner ≡ p →
      (q : pt (P.selected n (suc i) j k) ≡ V.expected n (suc i) j k (Edge.firstSlot n) arg) →
      PathP (λ t → prev .snd t ≡ end t) (cong (prev .fst) p) q →
      PathP (λ t → T.l t ≡ T.r t) (cong T.m E.path) q
    finish p e q sq = Rel.stack a b (prev .snd) end (cong T.m E.path) (cong (prev .fst) inner) q
      outer (Rel.fix-input (prev .snd) end (cong (cong (prev .fst)) e) sq)
