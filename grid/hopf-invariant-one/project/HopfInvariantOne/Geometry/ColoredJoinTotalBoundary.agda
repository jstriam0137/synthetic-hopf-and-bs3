{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.ColoredJoinTotalBoundary where

-- The actual successive-layer cohomology map after pullback along an
-- entire family of characteristic cells. The cell pair includes all
-- parameters at once and the disjoint basepoint in each total space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
import Cubical.Data.Sum.Base as S
import Cubical.Data.FinData.Base as F
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.Pushout.Base using (inl; inr; cofib∙)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as C
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as H
open import HopfInvariantOne.Geometry.ColoredJoinSkeleton
open import HopfInvariantOne.Geometry.ColoredJoinCells
open import HopfInvariantOne.Geometry.ColoredJoinFacetIncidence
open import HopfInvariantOne.Geometry.ColoredJoinAttachingMaps
import HopfInvariantOne.Geometry.ColoredJoinBoundaryComponents as Faces

import HopfInvariantOne.Geometry.ColoredJoinTotalAttachment as TotalAttachment

adjoin-map : {X Y : Type₀} → (X → Y) → plus X →∙ plus Y
adjoin-map f .fst = TotalAttachment.plus-map f
adjoin-map f .snd = refl

disk-arrow : (U : Type₀) (s : ℕ) → plus (U × boundary (pair (suc s))) →∙ plus (U × Disk (suc s))
disk-arrow U s = adjoin-map λ { (u , b) → u , into (pair (suc s)) b }

module At (B : Type₀) (ps : B → Colors) (s : ℕ)
  (U : Type₀) (base : U → B) (l : (u : U) → Label (ps (base u)) (suc s)) where
  Total : ℕ → Type₀
  Total n = Σ[ b ∈ B ] Stage (skeleton (ps b)) n
  advance : ∀ n → plus (Total n) →∙ plus (Total (suc n))
  advance n = adjoin-map λ { (b , x) → b , step (skeleton (ps b)) n x }
  upper = advance (suc s)
  predecessor = advance s

  src = boundary (pair (suc s))
  dst = Disk (suc s)
  local-step : plus (U × src) →∙ plus (U × dst)
  local-step = disk-arrow U s
  A : plus (U × src) →∙ plus (Total (suc s))
  A = adjoin-map λ { (u , b) → base u , attach (attachment (ps (base u)) (suc s) (l u)) b }
  X : plus (U × dst) →∙ plus (Total (suc (suc s)))
  X = adjoin-map λ { (u , z) → base u , read (ps (base u)) (suc s) (l u) z }
  commutes : (y : typ (plus (U × src))) → X .fst (local-step .fst y) ≡ upper .fst (A .fst y)
  commutes (S.inl (u , b)) = cong (λ a → S.inl (base u , a)) (square (attachment (ps (base u)) (suc s) (l u)) b)
  commutes (S.inr tt) = refl

  cell-map : cofib∙ (local-step .fst) →∙ cofib∙ (upper .fst)
  cell-map = C.cofiber-map∙ (local-step .fst) (upper .fst) (A .fst) (X .fst) commutes
  restriction-on-face : (i : F.Fin (suc (suc s))) (u : U) (h : Disk s) →
    A .fst (S.inl (u , Faces.side s i h)) ≡
    S.inl (base u , read (ps (base u)) s (delete (ps (base u)) s i (l u)) h)
  restriction-on-face i u h = cong (λ z → S.inl (base u , z)) (Faces.attaching-face (ps (base u)) s i (l u) h)

  module AtDegree (G : AbGroup ℓ-zero) (d : ℕ) where
    -- Specialize the two connecting maps. The rest of the long exact
    -- sequences stays at its generic parameters.
    module T = LES.Sequence upper G d using (connecting)
    module L = LES.Sequence local-step G d using (connecting)
    module S' = LES.Suspension G d
    module F' = H.Functor G (suc d)
    prev = C.PointedArrow.quotient predecessor
    Source = coHomRed d G (cofib∙ (predecessor .fst))
    differential : Source → coHomRed (suc d) G (cofib∙ (upper .fst))
    differential y = T.connecting .fst (coHomFun∙ d prev y)
    natural : (x : coHomRed d G (plus (Total (suc s)))) →
      coHomFun∙ (suc d) cell-map (T.connecting .fst x) ≡ L.connecting .fst (coHomFun∙ d A x)
    natural x = F'.compose cell-map (C.connecting∙ (upper .fst)) raised
      ∙ cong (λ f → coHomFun∙ (suc d) f raised) (C.connecting-natural∙ (local-step .fst) (upper .fst) (A .fst) (X .fst) commutes)
      ∙ sym (F'.compose (C.connecting∙ (local-step .fst)) (suspFun∙ (A .fst)) raised)
      ∙ cong (coHomFun∙ (suc d) (C.connecting∙ (local-step .fst))) (S'.up-natural A x)
      where raised = S'.up .fst x
    component : (y : Source) → coHomFun∙ (suc d) cell-map (differential y)
      ≡ L.connecting .fst (coHomFun∙ d (prev ∘∙ A) y)
    component y = natural (coHomFun∙ d prev y) ∙ cong (L.connecting .fst) (H.Functor.compose G d A prev y)
