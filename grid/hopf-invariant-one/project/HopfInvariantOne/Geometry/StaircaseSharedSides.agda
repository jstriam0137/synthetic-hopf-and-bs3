{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseSharedSides where

-- Genuine equalities of paths with prescribed fixed sides. The sides
-- are the shared, pre-existing vertex homotopies from ProjectionVertices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Vert
open import HopfInvariantOne.Geometry.StaircaseAllOverlapPaths using (Edges)
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)
import HopfInvariantOne.Geometry.RelativeVertexNormalization as Rel

module At {ℓ : Level} (grid : Stair.Grid ℓ) (n i j : ℕ) where
  module V = Vert.At grid
  module P = V.P
  module N = P.Next n i j
  module A = V.A

  module Interior (e : Edges n) (x : typ (A.Overlap n (suc i) j e)) where
    module Old = V.Edge n (suc i) j e x
    module New = V.Edge (suc n) i j (right e) x
    u : typ (V.S.Stair (suc n) i j)
    u = inr (Old.path i0)
    v : typ (V.S.Stair (suc n) i j)
    v = inr (Old.path i1)
    p : u ≡ v
    p = cong (V.S.tail n i j .fst) Old.path
    rearrange = V.in-tail n i j e x
    module Head where
      module H = New.SlotAt (left tt)
      fixed : PathP (λ t → H.l t ≡ H.r t) (cong H.m New.path) refl
      fixed = Rel.fix-input H.l H.r (cong (cong H.m) rearrange)
        (λ t s → N.first-ambient (p s) t)
      computes : H.normalized ≡ refl
      computes = Rel.read H.l H.r (cong H.m New.path) refl fixed

    module Tail (k : Slot n) where
      module T = New.SlotAt (right k)
      module R = Old.SlotAt k
      a = N.tail-ambient k u
      b = N.tail-ambient k v
      outer : PathP (λ t → a t ≡ b t) (cong T.m p) (cong R.m Old.path)
      outer t s = N.tail-ambient k (p s) t
      fixed : PathP (λ t → T.l t ≡ T.r t) (cong T.m New.path) R.normalized
      fixed = Rel.fix-input T.l T.r (cong (cong T.m) rearrange)
        (Rel.stack a b R.l R.r (cong T.m p) (cong R.m Old.path) R.normalized outer R.square)
      computes : T.normalized ≡ R.normalized
      computes = Rel.read T.l T.r (cong T.m New.path) R.normalized fixed

  module First (x : typ (A.Overlap (suc n) i j (left tt))) where
    module E = V.Edge (suc n) i j (left tt) x
    module H = E.SlotAt (left tt)
    α = V.source (suc n) i j (left tt) x
    β = V.target (suc n) i j (left tt) x
    private
      q = N.Q.left-ambient
      raw : cong q E.path ≡ sym (push (inr x))
      raw = cong-∙∙ q (sym α) (push x) β
        ∙ (λ t → doubleCompPath-filler refl (sym (push (inr x))) refl (~ t))
    fixed : PathP (λ t → H.l t ≡ H.r t) (cong H.m E.path) (sym (push (inr x)))
    fixed = subst (λ p → PathP (λ t → H.l t ≡ H.r t) (cong H.m E.path) p)
      raw (λ t s → N.first-ambient (E.path s) t)
    computes : H.normalized ≡ sym (push (inr x))
    computes = Rel.read H.l H.r (cong H.m E.path) _ fixed
