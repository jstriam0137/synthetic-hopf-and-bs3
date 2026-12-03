{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseEdgeVertices where

-- Index both endpoints of each actual gluing path by vertices of the
-- same globally indexed staircase; corrections do not depend on which
-- of the two neighbouring edges is used to enter a vertex.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inr)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseProjectionVertices as Ver
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths as Old
open Old using (Edges)

firstSlot : (n : ℕ) → Slot n
firstSlot zero = tt
firstSlot (suc n) = left tt
start end : (n : ℕ) → Edges n → Slot n
start (suc n) (left tt) = left tt
start (suc n) (right e) = right (start n e)
end (suc n) (left tt) = right (firstSlot n)
end (suc n) (right e) = right (end n e)

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  module V = Ver.Construction grid
  module P = V.P
  module S = P.S
  module A = Old.At grid
  open Stair.Grid grid renaming (horizontal to h; vertical to v; square to grid-square)

  enter : (n i j : ℕ) → typ (D i (n + j)) → typ (V.Vertex n i j (firstSlot n))
  enter zero i j x = x
  enter (suc n) i j x = x
  enters : (n i j : ℕ) (x : typ (D i (n + j))) →
    S.first n i j .fst x ≡ V.inclusion n i j (firstSlot n) .fst (enter n i j x)
  enters zero i j x = refl
  enters (suc n) i j x = refl

  a : (n i j : ℕ) (e : Edges n) → typ (A.Overlap n i j e) → typ (V.Vertex n i j (start n e))
  a (suc n) i j (left tt) x = h i (suc (n + j)) .fst x
  a (suc n) i j (right e) x = a n (suc i) j e x
  b : (n i j : ℕ) (e : Edges n) → typ (A.Overlap n i j e) → typ (V.Vertex n i j (end n e))
  b (suc n) i j (left tt) x = enter n (suc i) j (v (suc i) (n + j) .fst x)
  b (suc n) i j (right e) x = b n (suc i) j e x

  source : (n i j : ℕ) (e : Edges n) (x : typ (A.Overlap n i j e)) →
    A.edge n i j e x .fst ≡ V.inclusion n i j (start n e) .fst (a n i j e x)
  source (suc n) i j (left tt) x = refl
  source (suc n) i j (right e) x = cong inr (source n (suc i) j e x)
  target : (n i j : ℕ) (e : Edges n) (x : typ (A.Overlap n i j e)) →
    A.edge n i j e x .snd .fst ≡ V.inclusion n i j (end n e) .fst (b n i j e x)
  target (suc n) i j (left tt) x = cong inr (enters n (suc i) j (v (suc i) (n + j) .fst x))
  target (suc n) i j (right e) x = cong inr (target n (suc i) j e x)

  module Edge (n i j : ℕ) (e : Edges n) (x : typ (A.Overlap n i j e)) where
    -- Underlying segment with endpoints the literal chosen vertex inclusions.
    path : V.inclusion n i j (start n e) .fst (a n i j e x)
      ≡ V.inclusion n i j (end n e) .fst (b n i j e x)
    path = sym (source n i j e x) ∙∙ A.edge n i j e x .snd .snd ∙∙ target n i j e x
    -- Once the endpoints are presented as vertices, these tracks are the
    -- very same vertex homotopies used elsewhere in this staircase.
    module SlotAt (k : Slot n) where
      m = λ (z : typ (S.Stair n i j)) → P.layer-projection n i j k .fst (inr z)
      l = V.computes n i j k (start n e) (a n i j e x)
      r = V.computes n i j k (end n e) (b n i j e x)
      normalized : V.expected n i j k (start n e) (a n i j e x)
        ≡ V.expected n i j k (end n e) (b n i j e x)
      normalized = sym l ∙∙ cong m path ∙∙ r
      square : PathP (λ t → l t ≡ r t) (cong m path) normalized
      square t = doubleCompPath-filler (sym l) (cong m path) r t

  in-tail : (n i j : ℕ) (e : Edges n) (x : typ (A.Overlap n (suc i) j e)) →
    Edge.path (suc n) i j (right e) x ≡ cong (S.tail n i j .fst) (Edge.path n (suc i) j e x)
  in-tail n i j e x = sym (cong-∙∙ (S.tail n i j .fst) (sym (source n (suc i) j e x))
    (A.edge n (suc i) j e x .snd .snd) (target n (suc i) j e x))
