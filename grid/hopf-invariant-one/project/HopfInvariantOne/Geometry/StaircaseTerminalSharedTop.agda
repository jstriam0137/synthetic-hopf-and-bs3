{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.StaircaseTerminalSharedTop where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using () renaming (inl to left; inr to right)
open import Cubical.HITs.Pushout.Base using (push; inr; cofib)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.StaircaseTopTailReadout as Read
import HopfInvariantOne.Geometry.StaircaseFirstTrack as Corr
import HopfInvariantOne.Geometry.StaircaseLocalLayer as Local
import HopfInvariantOne.Geometry.PasteOverlapFaces as Paste
import HopfInvariantOne.Geometry.RelativeVertexNormalization as Rel

import HopfInvariantOne.Geometry.TotalCofiberComparisonPoint as Point

module At {ℓ : Level} (grid : Stair.Grid ℓ) (i j : ℕ) (x : typ (Stair.Grid.D grid (suc i) (suc j))) where
  module R = Read.At grid 0 i j x
  module S = R.AtSlot tt
  module L = Local.Construction grid (suc i) j
  private
    module Top = Point.Construction
      (Stair.Grid.horizontal grid (suc i) (suc j) .fst) (Stair.Grid.vertical grid (suc (suc i)) j .fst)
      (Stair.Grid.vertical grid (suc i) j .fst) (Stair.Grid.horizontal grid (suc i) j .fst)
      (λ a k → Stair.Grid.square grid (suc i) j (~ k) .fst a)
  module C = L.LeftFace x
  module T = Corr.At.Base grid (suc i) j x
  private
    k = R.N.Q.right-ambient
    inc : typ (L.S.Stair 0 (suc i) j) → cofib (L.S.step 0 (suc i) j .fst)
    inc = inr
    residual = C.source ∙ cong inc
      (λ s → L.V.step-first 0 (suc i) j s .fst x)
    flat = Paste.erase inc C.source _ T.track
  opaque
    straight : R.inner ≡ C.source
    straight = cong-∙∙ k (sym (R.G.source 1 i j (left tt) x)) (push x)
         (R.G.target 1 i j (left tt) x)
      ∙ (λ t → doubleCompPath-filler refl residual refl (~ t)) ∙ flat

    at-point : S.prev .snd ≡ L.T.cone-base
    at-point = sym (rUnit (L.equivalence .snd))
      ∙ sym (lUnit (L.T.comparison .snd)) ∙ Top.comparison-point
    based : PathP (λ t → S.prev .snd t ≡ S.end t) (cong (S.prev .fst) C.source) C.H.normal
    based = subst (λ h → PathP (λ t → h t ≡ S.end t) (cong (S.prev .fst) C.source) C.H.normal)
        (sym at-point) C.face

  fixed : PathP (λ t → S.T.l t ≡ S.T.r t) (cong S.T.m R.E.path) C.H.normal
  fixed = S.finish C.source straight C.H.normal based
  computes : S.T.normalized ≡ C.H.normal
  computes = Rel.read S.T.l S.T.r (cong S.T.m R.E.path) C.H.normal fixed
