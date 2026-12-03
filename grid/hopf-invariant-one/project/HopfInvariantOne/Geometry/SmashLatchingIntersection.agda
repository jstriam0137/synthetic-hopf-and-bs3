{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashLatchingIntersection where

-- Paste the computed fixed-side square to the common null on the intersection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.StaircaseLatchingArrow as Latch
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.StaircaseIncidence as Pair
import HopfInvariantOne.Geometry.RelativeVertexNormalization as Rel
import HopfInvariantOne.Geometry.CofiberCounit as C
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

import HopfInvariantOne.Geometry.SmashLatchingArms as Arms

module At {ℓ : Level} (F G : ℕ → Pointed ℓ) (f : (i : ℕ) → F (suc i) →∙ F i) (g : (j : ℕ) → G (suc j) →∙ G j) where
  open Arms.At F G f g

  module Cell {n : ℕ} {k : Slot n} {e : Edges n} (m : Pair.Miss n k e) (i j : ℕ) where
    module L = Latch.Face grid n i j e using (L; U; W; inclusion; ab; ba)
    X = S.selected n i j k
    projection = S.layer-projection n i j k
    total : L.L →∙ X
    total = projection ∘∙ (C.PointedArrow.quotient (Down.step n i j) ∘∙ L.inclusion)
    l : (u : typ L.U) → total .fst (inl u) ≡ pt X
    l u = S.computes n i j k (Edge.start n e) u ∙ left-zero m i j u
    r : (w : typ L.W) → total .fst (inr w) ≡ pt X
    r w = S.computes n i j k (Edge.end n e) w ∙ right-zero m i j w
    module On (x : typ (A.Overlap n i j e)) where
      module Q = H.Face n i j k e x using (form; L; T; m; p; fixed)
      z : PathP (λ t → left-zero m i j (L.ab x) t ≡ right-zero m i j (L.ba x) t) Q.form refl
      z = subst2 (λ a b → PathP (λ t → a t ≡ b t) Q.form refl)
        (left-agrees m i j x) (right-agrees m i j x) (H.zero-face m i j x)
      glue : PathP (λ t → l (L.ab x) t ≡ r (L.ba x) t) (cong (total .fst) (push x)) refl
      glue = Rel.stack Q.L Q.T (left-zero m i j (L.ab x)) (right-zero m i j (L.ba x))
        (cong Q.m Q.p) Q.form refl Q.fixed z
