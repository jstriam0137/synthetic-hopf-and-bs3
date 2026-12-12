{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IntrinsicAdamsSecondPage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.RelativeOperationDual as Rel
import HopfInvariantOne.Geometry.OperationDualDifferential as Op
import HopfInvariantOne.Geometry.FiniteLayerEvaluationDuality as Finite
import HopfInvariantOne.Geometry.FiniteEMRelativeComplex as Relative

module Pair {X : Pointed₀} {L M : EMCoordinates} (f : Observations X L) (g : Observations (Stage.next f) M) (n : ℕ) where
  module F where
    module S₁ = Stage g using (projection)
    module A₀ = Finite.StageAgreement f using (evaluation-agrees)
    module A₁ = Finite.StageAgreement g using (evaluation-agrees)
    module D where
      open Finite.TwoStages.Next.D f g public using (relative-first-differential; differential-evaluation-duality)
      module H (d : ℕ) = Finite.TwoStages.Next.D.H f g d using (differential)
  module A = Rel.At f (suc n) using (π; evaluating)
  module B = Rel.At g n using (module D; evaluating)
  chain-square : (x : A.π .fst) → B.evaluating .fst (F.D.relative-first-differential n .fst x) ≡
    Op.Step.precompose F.S₁.projection (Stage.projection f) (3 + n) .fst (A.evaluating .fst x)
  chain-square x = B.D.equal _ _ λ u →
    sym (F.A₁.evaluation-agrees n u (F.D.relative-first-differential n .fst x))
      ∙ sym (F.D.differential-evaluation-duality n u x)
      ∙ F.A₀.evaluation-agrees (suc n) (F.D.H.differential (3 + n) .fst u) x

import HopfInvariantOne.Comparison.Homology as H

module Three {X : Pointed₀} {L M N : EMCoordinates} (x : Observations X L) (y : Observations (Stage.next x) M)
  (z : Observations (Stage.next y) N) (n : ℕ) where
  module A = Rel.At x (2 + n) using (module G; evaluating; equivalence)
  module B = Rel.At y (suc n) using (module G; evaluating; equivalence)
  module C = Rel.At z n using (module G; evaluating; equivalence)
  geometric = Relative.First.Second.Third.complex x y z n
  linear = Op.Three.complex (Stage.projection z) (Stage.projection y) (Stage.projection x) (3 + n)
  compare : H.ChainMap geometric linear
  compare .H.ChainMap.onIncoming = A.evaluating
  compare .H.ChainMap.onMiddle = B.evaluating
  compare .H.ChainMap.onOutgoing = C.evaluating
  compare .H.ChainMap.incoming-square = Pair.chain-square x y (suc n)
  compare .H.ChainMap.outgoing-square = Pair.chain-square y z n
  equivalence : A.G.Complete → B.G.Complete → C.G.Complete →
    AbGroupEquiv (H.Construction.Homology geometric) (H.Construction.Homology linear)
  equivalence a b c = H.Induced.homology-equivalence-from-middle-equiv compare (B.equivalence b .fst .snd)
    (isEquiv→isSurjection (A.equivalence a .fst .snd))
    (λ v killed → sym (retEq (C.equivalence c .fst) v)
      ∙ cong (invEq (C.equivalence c .fst)) (killed ∙ sym (IsGroupHom.pres1 (C.evaluating .snd)))
      ∙ retEq (C.equivalence c .fst) _)
