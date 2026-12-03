{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.StableSphereFirstPrimitivePage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤-+ˡ; <-+ˡ; <-irrefl)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Page
import HopfInvariantOne.Geometry.CanonicalSphereFirstDualPage as Cycle
import HopfInvariantOne.Geometry.RelativeOperationDual as Rel
import HopfInvariantOne.Geometry.AdamsLayerLowerRestriction as Lower
import HopfInvariantOne.Geometry.FiniteAdamsLayerExactness as LES
import HopfInvariantOne.Geometry.GeometricSyzygyDual as Syz
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Primitive
import HopfInvariantOne.Comparison.Homology as H

module Window (b w : ℕ) (room : w ≤ suc b) where
  base = suc b
  n = 5 + b
  private
    module T = Sphere.Window base w room using (module T; module At)
    module S = T.At 2 using (first; continuation; module I)
    module I = Initial.Initial (4 + b) using (module S; restriction-zero; other-degree)
    module R = Page.Window base w room using (module Triple; module Single)
  Continuation = T.T.Tower 2 S.I.S.next
  presentation : PT.∥ Continuation ∥₁
  presentation = S.continuation
  module In (q : ℕ) (pos : 0 < q) (ok : q ≤ w) where
    m = b + q
    N = 3 + m
    private
      module D = Rel.At S.I.observations (2 + m) using (coordinates; π)
      off : n ≡ n + q → Empty.⊥
      off eq = <-irrefl (subst (n <_) (sym eq) (subst (_< n + q) (+-zero n) (<-+ˡ {k = n} pos)))
      incoming-prop : isProp (D.π .fst)
      incoming-prop a c = sym (retEq (D.coordinates .fst) a) ∙ cong (invEq (D.coordinates .fst))
        (funExt λ j → funExt λ p → Empty.rec (off p)) ∙ retEq (D.coordinates .fst) c
      module P = Primitive.At I.S.projection N using (Forms; module Using)
    Forms = P.Forms
    module Actual (tail : Continuation) where
      private
        module A = R.Triple.In {h = 0} (S.first , tail) m q ok refl using (module P; compare)
        module B = T.T.Layer (tail .fst) using (module S; kills)
        module C = T.T.Layer (tail .snd .fst) using (module S; kills)
        op-small : isProp (H.ShortComplex.Incoming A.P.linear .fst)
        op-small = isOfHLevelRespectEquiv 1
          (Rel.At.equivalence S.I.observations (2 + m) (R.Single.complete S.first (2 + m) q ok refl) .fst) incoming-prop
        module L = Cycle.NoBoundaries A.P.linear op-small using (classes)
        module Z = Syz.At C.S.projection B.S.projection I.S.projection N using (δ; module Exact)
        module V = P.Using C.S.projection B.S.projection
          (λ d bound → Lower.Window.At.kills base w room (tail .fst) d (≤-trans bound (≤-+ˡ {k = 4 + b} ok))) using (equivalence)
        onto : isSurjective Z.δ
        onto x = LES.Pair.augmentation-exact B.S.projection I.S.projection (suc N) (B.kills q ok) x
          (I.other-degree (suc N) (λ p → off (sym p)) _)
        module K = LES.Triple C.S.projection B.S.projection I.S.projection N (C.kills q ok) (I.restriction-zero (suc N)) using (kernel-to-image)
      E₂ = H.Construction.Homology A.P.geometric
      geometric-cycles = H.Construction.Cycles A.P.geometric
      classes : AbGroupEquiv geometric-cycles E₂
      classes = Cycle.NoBoundaries.classes A.P.geometric incoming-prop
      abstract
        equivalence : AbGroupEquiv E₂ Forms
        equivalence = compGroupEquiv A.compare (compGroupEquiv (invGroupEquiv L.classes)
          (invGroupEquiv (compGroupEquiv V.equivalence (Z.Exact.equivalence onto K.kernel-to-image))))
