{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashProjectedBoundaryCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.HITs.Susp.Properties using (suspFunComp)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.ProjectedLayerBoundary as Bound
import HopfInvariantOne.Geometry.SmashLatchingArms as Arms
import HopfInvariantOne.Geometry.StaircaseEdgeVertices as Edge
import HopfInvariantOne.Geometry.StaircaseLatchingArrow as Latching
import HopfInvariantOne.Geometry.StaircaseCellSquare as Cells
import HopfInvariantOne.Geometry.StaircasePointedCellSquare as PointedCell
open import HopfInvariantOne.Geometry.StaircaseLayerProjections using (Slot)

private
  compose : ∀ {ℓ} {X Y Z : Pointed ℓ} (h : Y →∙ Z) (g : X →∙ Y)
    → suspFun∙ (h .fst) ∘∙ suspFun∙ (g .fst) ≡ suspFun∙ ((h ∘∙ g) .fst)
  compose h g = sym (ΣPathP (suspFunComp (h .fst) (g .fst) , rUnit refl))

module At {ℓ : Level} (F G : ℕ → Pointed ℓ)
  (f : (i : ℕ) → F (suc i) →∙ F i) (g : (j : ℕ) → G (suc j) →∙ G j) where
  module O where
    open Arms.At F G f g using (grid) public
    module H where
      module Face = Arms.At.H.Face F G f g using (form; fixed)
    module S = Arms.At.S F G f g using (selected; layer-projection; expected; computes)
    module Down = Arms.At.Down F G f g using (step)
  module C where
    open Cells.At O.grid using (attachment) public
    module V = Cells.At.V O.grid using (inclusion)
    module K = Cells.At.K O.grid using (join)
  module P = PointedCell.At O.grid using (square)

  module Vertex (n i j : ℕ) (a : Slot n) (k : Slot (suc n)) where
    s = suc n
    e = Cells.edgeOfSlot n a
    module L where
      open Latching.Face O.grid s i j e using (L; inclusion) public
      module A = Latching.Face.A O.grid s i j e using (Overlap)
    module Q (x : typ (L.A.Overlap s i j e)) = O.H.Face s i j k e x using (form; fixed)
    d = O.Down.step n i j
    q = Cof.PointedArrow.quotient (O.Down.step s i j)
    projection = O.S.layer-projection s i j k
    l = L.inclusion
    attach = C.attachment n i j a
    b = C.V.inclusion n i j a
    square : (x : typ L.L) → b .fst (attach .fst x) ≡ d .fst (l .fst x)
    square x t = P.square n i j a (~ t) .fst x
    module B = Bound.At attach d l b square q projection

    -- On an incident arm these vertex values are the smash of the two
    -- quotient maps. The opposite arm is constant. The last clause
    -- retains the transported local cone path on their intersection.
    normal : typ L.L → typ (O.S.selected s i j k)
    normal (inl u) = O.S.expected s i j k (Edge.start s e) u
    normal (inr w) = O.S.expected s i j k (Edge.end s e) w
    normal (push x t) = Q.form x t

    restricts : (z : typ L.L) → projection .fst (q .fst (l .fst z)) ≡ normal z
    restricts (inl u) = O.S.computes s i j k (Edge.start s e) u
    restricts (inr w) = O.S.computes s i j k (Edge.end s e) w
    restricts (push x t) r = Q.fixed x r t

    -- Component of the boundary of the actual pointed attaching square.
    boundary : B.projected ≡ suspFun∙ normal ∘∙ Cof.connecting∙ (attach .fst)
    boundary = ∘∙-assoc sp (sq ∘∙ δ) cm
      ∙ cong (sp ∘∙_) (∘∙-assoc sq δ cm)
      ∙ cong (λ x → sp ∘∙ (sq ∘∙ x)) (Cof.connecting-natural∙ _ _ _ _ square)
      ∙ cong (sp ∘∙_) (sym (∘∙-assoc sq sl δa))
      ∙ cong (λ x → sp ∘∙ (x ∘∙ δa)) (compose q l)
      ∙ sym (∘∙-assoc sp (suspFun∙ ((q ∘∙ l) .fst)) δa)
      ∙ cong (_∘∙ δa) (compose projection (q ∘∙ l) ∙ cong suspFun∙ (funExt restricts))
      where
      sp = suspFun∙ (projection .fst)
      sq = suspFun∙ (q .fst)
      sl = suspFun∙ (l .fst)
      δ = Cof.connecting∙ (d .fst)
      δa = Cof.connecting∙ (attach .fst)
      cm = B.cofiber-map
