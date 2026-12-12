{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Sixty where

private
  module HighSpan28 where
    -- Adapted from StemThree.LowSpan24. All five degree-nine words are covered.

    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
    open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ)
    open import Cubical.Data.Bool using (true; false)
    open import Cubical.Algebra.AbGroup.Base
    open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective)
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; isInjective→isMono)
    import HopfInvariantOne.Geometry.StableWordInduction as WordInduction
    open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr; coHomFun∙; coHomHom∙; 0ₕ∙)
    import Cubical.HITs.PropositionalTruncation as PT
    import StemSeven.HighFirstStage as First

    import StemSeven.HighWords as Words9

    open Words9.Initial

    module At (r : First.Stage.R.RealizationData) where
      private
        open Words9.At r using (module F; module Connecting;
          module D; module Source; module Target; Covered; word-covered)
        covers-em : (x : coHomRed 29 ℤ/2 K) → Covered (pull x)
        covers-em = WordInduction.At.IntoImage.covers 19 9 (10 , refl)
          D.differential (coHomHom∙ 29 read) (λ w p a → word-covered w a p)

        covers-layer : isSurjective D.differential
        covers-layer x = subst Covered (snd (represents x)) (covers-em (fst (represents x)))

      abstract
        span : isSurjective (coHomHom∙ {G = ℤ/2} 28 F.C.quotient)
        span y = PT.map (λ { (z , p) → z , isInjective→isMono Connecting.connecting
          (Connecting.connecting-injective-if-restriction-zero restriction-vanishes)
          {x = coHomFun∙ 28 F.C.quotient z} {y = y} p })
          (covers-layer (Connecting.connecting .fst y))

import StemSeven.SixtyFromSpan as Test

span : Test.Span
span r _ = HighSpan28.At.span r

open Test.Given span public using (sixty-nonzero; module FromSquare)
