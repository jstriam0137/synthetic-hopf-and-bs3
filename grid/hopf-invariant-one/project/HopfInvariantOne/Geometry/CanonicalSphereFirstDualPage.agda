{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalSphereFirstDualPage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; znots)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv; compGroupEquiv; invGroupEquiv)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteIntrinsicAdamsPage as Page
import HopfInvariantOne.Geometry.RelativeOperationDual as Rel
import HopfInvariantOne.Comparison.Homology as H

module NoBoundaries (c : H.ShortComplex ℓ-zero) (vanishes : isProp (H.ShortComplex.Incoming c .fst)) where
  module G = H.Construction c using (Cycles; Homology; classHom; boundaryHom; class-zero→image; class-surjective; module Zg)
  private
    injective : isInjective G.classHom
    injective x killed = PT.rec (G.Zg.is-set _ _) (λ { (a , p) → sym p
      ∙ cong (G.boundaryHom .fst) (vanishes a _) ∙ IsGroupHom.pres1 (G.boundaryHom .snd) }) (G.class-zero→image x killed)
  classes : AbGroupEquiv G.Cycles G.Homology
  classes = BijectionIsoToGroupEquiv (bijIso G.classHom injective G.class-surjective)

private
  room : 17 ≤ 56
  room = 39 , refl
  module T = Sphere.Window 56 17 room using (module T; module At)
  module S = T.At 2 using (first; continuation; module I)
  module R = Page.Window 56 17 room using (module Triple)
  module D = Rel.At S.I.observations 73 using (coordinates; π)
  off : ¬ (60 ≡ 76)
  off e = znots (cong (_∸ 60) e)
  incoming-prop : isProp (D.π .fst)
  incoming-prop a b = sym (retEq (D.coordinates .fst) a) ∙ cong (invEq (D.coordinates .fst))
    (funExt λ j → funExt λ p → Empty.rec (off p)) ∙ retEq (D.coordinates .fst) b

Continuation = T.T.Tower 2 S.I.S.next
presentation : PT.∥ Continuation ∥₁
presentation = S.continuation
module Actual (tail : Continuation) where
  module E = R.Triple.In {h = 0} (S.first , tail) 71 16 (1 , refl) refl using (module P; compare)
  E₂ = H.Construction.Homology E.P.geometric
  geometric-cycles = H.Construction.Cycles E.P.geometric
  classes : AbGroupEquiv geometric-cycles E₂
  classes = NoBoundaries.classes E.P.geometric incoming-prop
  -- Give the actual operation-linear cycles with the same comparison.
  module Head = Page.Window.Single 56 17 room S.first using (complete)
  operation-incoming-prop : isProp (H.ShortComplex.Incoming E.P.linear .fst)
  operation-incoming-prop = isOfHLevelRespectEquiv 1 (Rel.At.equivalence S.I.observations 73 (Head.complete 73 16 (1 , refl) refl) .fst) incoming-prop
  module Linear = NoBoundaries E.P.linear operation-incoming-prop using (classes)
  operation-cycles = H.Construction.Cycles E.P.linear
  actual-operation-cycles : AbGroupEquiv E₂ operation-cycles
  actual-operation-cycles = Cubical.Algebra.Group.MorphismProperties.compGroupEquiv E.compare
    (Cubical.Algebra.Group.MorphismProperties.invGroupEquiv Linear.classes)
