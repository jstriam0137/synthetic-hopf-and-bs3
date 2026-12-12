{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ReducedPowerTest where

-- The first operation is constructed. Only its degree-four consequence
-- is needed: on its homotopy fibre, the reduced cube must be null.
-- The quantifier over h only chooses an additivity homotopy whose mere
-- existence is proved in ReducedPower. No choice of a second operation
-- or nonvanishing of a homotopy class is part of the hypothesis.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import StemSeven.ReducedPower public using (ThreeLaw; additive₃; module With; eight)
open import StemSeven.ReducedPowerLoops public using (step; module On)
open import StemSeven.JamesModThreeWeak using (module Twelve; cube)
import StemSeven.JamesModThreeWeak as Weak
open import StemSeven.JamesAdemCube using (zero-cube)
open import StemSeven.JamesThirdCell using (Nonzero)

φ : (h : ThreeLaw) → coHomK 4 → Weak.On.V (With.operation h)
φ h = Weak.On.φ (With.operation h)

Null : ThreeLaw → Type₀
Null h = Weak.Null (With.operation h)

Test : Type₀
Test = PT.∥ Σ[ h ∈ ThreeLaw ] Null h ∥₁

abstract
  uniform : ((h : ThreeLaw) → PT.∥ Null h ∥₁) → Test
  uniform law = PT.rec PT.squash₁ (λ h → PT.map (h ,_) (law h)) additive₃

  weaker : Test → Weak.Test
  weaker = PT.map λ { (h , law) → With.operation h , law }

  nonzero : Test → Nonzero
  nonzero t = Weak.nonzero (weaker t)
