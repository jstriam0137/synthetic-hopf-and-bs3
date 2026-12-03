{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.StaircaseCartesianHeadSource where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to first)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; suspFun)
import HopfInvariantOne.Geometry.StaircaseCellInclusions as Include
import HopfInvariantOne.Geometry.SmashProjectedBoundaryCells as Cells
import HopfInvariantOne.Geometry.CofiberCounit as C₀
import HopfInvariantOne.Continuation.CartesianStaircaseCellChart as Cart
import HopfInvariantOne.Continuation.CartesianStaircaseHeadIncidences as Two
import HopfInvariantOne.Continuation.SmashHeadTotalConnecting as Head
import HopfInvariantOne.Geometry.VerticalStaircaseLayers as Layers
import HopfInvariantOne.Geometry.Staircase as Stair

module At (F G : ℕ → Pointed₀) (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (n i j : ℕ) where
  private module All = Cells.At F G f g using (module O; module C; module Vertex)
  private
    module V = Layers.Construction All.O.grid using (module V; WedgeLayers; equivalence)
    module D = V.V using (step; step-first; module S)
    r = suc (n + j)
  module H = Head.At (f i) (g r) (D.step n (suc i) j) (D.S.first (suc n) (suc i) j)
    (D.S.first n (suc i) j ∘∙ Stair.Grid.vertical All.O.grid (suc i) (n + j)) (D.step-first n (suc i) j)
    (V.WedgeLayers n (suc i) j) (V.equivalence n (suc i) j) using (enter; connects; latch; named-entry; entry-computes)
  module M = All.Vertex (suc n) i j (first tt) (first tt) using (d; l; b; attach; square; module B)
  module C = Cart.At (f i) (g r) using (module X; module N; vertex)
  module R = Two.At.Next F G f g n i j using (module Source)
  private
    module N = C.N.N using (module S; module X; latching; comparison; connecting-square)
    module P = R.Source using (probe; connecting; latch)
    δ = C₀.connecting (M.d .fst)
    δ₀ = C₀.connecting (N.S.attachment .fst)
    δ₁ = C₀.connecting (M.attach .fst)
    δx = C₀.connecting N.X.attach
    join = All.C.K.join n i j .fst
    v = M.l .fst
    first-pair : (x : N.X.Latch) → H.latch (N.latching x) ≡ join (P.latch x)
    first-pair (inl _) = refl
    first-pair (inr _) = refl
    first-pair (push _ _) = refl
    pair : (x : N.X.Latch) → H.latch (N.latching x) ≡ v (P.latch x)
    pair x = first-pair x ∙ sym (Include.At.head-enter All.O.grid n i j (P.latch x))
    s : (z : Susp N.X.Latch) → suspFun H.latch (suspFun N.latching z) ≡ suspFun v (suspFun P.latch z)
    s north = refl
    s south = refl
    s (merid x j) k = merid (pair x k) j
  native = M.B.cofiber-map ∘∙ P.probe
  private
    at-source : (x : typ N.X.total) → δ (H.enter (C.vertex .fst x)) ≡ suspFun H.latch (suspFun N.latching (δx x))
    at-source x = H.connects x
    at-cell : (x : typ N.X.total) → suspFun v (suspFun P.latch (δx x)) ≡ suspFun v (δ₁ (P.probe .fst x))
    at-cell x = cong {x = suspFun P.latch (δx x)} {y = δ₁ (P.probe .fst x)} (suspFun v) (λ i → P.connecting (~ i) .fst x)
    at-probe : (x : typ N.X.total) → suspFun v (δ₁ (P.probe .fst x)) ≡ δ (native .fst x)
    at-probe x = λ i → C₀.connecting-natural (M.attach .fst) (M.d .fst) v (M.b .fst) M.square (~ i) (P.probe .fst x)
  abstract
    connects : (x : typ N.X.total) →
      δ (H.enter (C.vertex .fst x)) ≡ δ (native .fst x)
    connects x = at-source x ∙ s (δx x) ∙ at-cell x ∙ at-probe x
