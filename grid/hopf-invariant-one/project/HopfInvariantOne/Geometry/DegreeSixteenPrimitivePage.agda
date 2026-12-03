{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenPrimitivePage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (_∸_; snotz)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
import HopfInvariantOne.Geometry.CanonicalSphereFirstDualPage as Page
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.AdamsLayerLowerRestriction as Lower
import HopfInvariantOne.Geometry.FiniteAdamsLayerExactness as LES
import HopfInvariantOne.Geometry.GeometricSyzygyDual as Syz
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Primitive

private
  room : 17 ≤ 56
  room = 39 , refl
  module T = Stages.Window 56 17 room using (Layer)
  module I = Initial.Initial 59 using (module S; other-degree; restriction-zero)
  module R = Primitive.At I.S.projection 74 using (Forms; composite; AugmentationIdeal; module Using)
Continuation = Page.Continuation
presentation : PT.∥ Continuation ∥₁
presentation = Page.presentation
-- This group depends only on the single-coefficient fundamental sphere stage.
Forms = R.Forms
module Actual (tail : Continuation) where
  module E = Page.Actual tail using (E₂; actual-operation-cycles)
  module B = T.Layer (tail .fst) using (module S; kills)
  module C = T.Layer (tail .snd .fst) using (module S; kills)
  private
    module S = Syz.At C.S.projection B.S.projection I.S.projection 74 using (δ; module Exact)
    module V = R.Using C.S.projection B.S.projection (λ d b → Lower.Window.At.kills 56 17 room (tail .fst) d (≤-trans b (1 , refl))) using (equivalence)
    onto : isSurjective S.δ
    onto x = LES.Pair.augmentation-exact B.S.projection I.S.projection 75 (B.kills 16 (1 , refl)) x
      (I.other-degree 75 (λ p → snotz (cong (_∸ 60) p)) _)
    module Ex = LES.Triple C.S.projection B.S.projection I.S.projection 74 (C.kills 16 (1 , refl)) (I.restriction-zero 75)
      using (kernel-to-image)
  abstract
    equivalence : AbGroupEquiv E.E₂ Forms
    equivalence = compGroupEquiv E.actual-operation-cycles (invGroupEquiv (compGroupEquiv V.equivalence (S.Exact.equivalence onto Ex.kernel-to-image)))
