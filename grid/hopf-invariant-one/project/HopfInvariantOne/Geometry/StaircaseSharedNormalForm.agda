{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseSharedNormalForm where

-- Each equality is between fixed-endpoint paths over THE vertex
-- identifications from ProjectionVertices. No segment total-space
-- equality is used to infer a relative or pointed path equality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; zero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (push; inr)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.StaircaseSharedSides as Head
import HopfInvariantOne.Geometry.StaircaseTerminalSharedTop as Last
import HopfInvariantOne.Geometry.StaircaseSuccessorSharedTop as Step
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  module G = Edge.At grid
  module E = G.Edge
  module A = G.A
  source target : (n i j : ℕ) (k : Slot n) (e : Edges n) (x : typ (A.Overlap n i j e)) → typ (G.P.selected n i j k)
  source n i j k e x = G.V.expected n i j k (Edge.start n e) (G.a n i j e x)
  target n i j k e x = G.V.expected n i j k (Edge.end n e) (G.b n i j e x)

  form : (n i j : ℕ) (k : Slot n) (e : Edges n) (x : typ (A.Overlap n i j e)) →
      source n i j k e x ≡ target n i j k e x
  form (suc n) i j (left tt) (left tt) x = sym (push (inr x))
  form (suc n) i j (left tt) (right e) x = refl
  form (suc n) i j (right k) (right e) x = form n (suc i) j k e x
  form (suc zero) i j (right tt) (left tt) x = Last.At.C.H.normal grid i j x
  form (suc (suc n)) i j (right (left tt)) (left tt) x = Step.At.C.path grid n i j x
  form (suc (suc n)) i j (right (right k)) (left tt) x = refl

  computes : (n i j : ℕ) (k : Slot n) (e : Edges n) (x : typ (A.Overlap n i j e)) →
    E.SlotAt.normalized n i j e x k ≡ form n i j k e x
  computes (suc n) i j (left tt) (left tt) x = Head.At.First.computes grid n i j x
  computes (suc n) i j (left tt) (right e) x = Head.At.Interior.Head.computes grid n i j e x
  computes (suc n) i j (right k) (right e) x = Head.At.Interior.Tail.computes grid n i j e x k ∙ computes n (suc i) j k e x
  computes (suc zero) i j (right tt) (left tt) x = Last.At.computes grid i j x
  computes (suc (suc n)) i j (right (left tt)) (left tt) x = Step.At.Second.computes grid n i j x
  computes (suc (suc n)) i j (right (right k)) (left tt) x = Step.At.Later.computes grid n i j x k

  fixed : (n i j : ℕ) (k : Slot n) (e : Edges n) (x : typ (A.Overlap n i j e)) →
    let module S = E.SlotAt n i j e x k in
    PathP (λ t → S.l t ≡ S.r t) (cong S.m (E.path n i j e x)) (form n i j k e x)
  fixed n i j k e x = subst (λ q → PathP (λ t → S.l t ≡ S.r t) (cong S.m (E.path n i j e x)) q)
    (computes n i j k e x) S.square
    where module S = E.SlotAt n i j e x k
