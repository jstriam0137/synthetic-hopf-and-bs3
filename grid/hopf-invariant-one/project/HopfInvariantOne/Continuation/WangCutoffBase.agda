{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangCutoffBase where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangBigradedOperations as Wang
import HopfInvariantOne.Geometry.CanonicalSixStageShiftedArrow as Ref
import HopfInvariantOne.Geometry.WangMilnorTargetFamily as Target
import HopfInvariantOne.Geometry.OrientedCanonicalCutoffZigzag as Orient
import HopfInvariantOne.Geometry.WangForwardValueAt as Value
import HopfInvariantOne.Continuation.BelowCutoffSourceInjection as High
import HopfInvariantOne.Continuation.ReaderTargetInjection as Low
import HopfInvariantOne.Continuation.CutoffFirstLineTransport as Line
import HopfInvariantOne.Continuation.CutoffNonzeroZigzag as Chase

module At (r w : ℕ) (room : w ≤ 53 + r) (within : 17 ≤ w) where
  private
    module C = Orient.At r w room within using (Base; High; module Given)

  module On (wide : C.High) where
    private
      module WW = Target.At.Bar (52 + r) w room wide using (Comparison)
    module From (choice : WW.Comparison) (inside : 16 ≤ w) where
      private
        module V = Value.Window.From (52 + r) w room wide choice 0 within using (value)
        Goal = V.value inside ≡ Wang.At.expected 0
        prop : isProp Goal
        prop = AbGroupStr.is-set (Wang.At.Target 0 .snd) _ _
        conclude : (old : C.Base) (joint : C.Given.Joint old wide) → HSpace (S₊∙ 7) → Goal
        conclude old joint seven = Line.At.AtSixteen.Read.base r w room wide inside within choice
          (Chase.At.On.hit r w room within old wide joint seven
            (Low.At.On.injective r w room within old wide joint)
            (High.At.On.injective r w room within old wide joint))
      abstract
        base : HSpace (S₊∙ 7) → V.value inside ≡ Wang.At.expected 0
        base seven = PT.rec prop (λ old → PT.rec prop (λ joint → conclude old joint seven)
          (C.Given.choose old wide)) Ref.presentation
