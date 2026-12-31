{-# OPTIONS --safe --cubical --guardedness #-}
module ProbeContext where

-- The two comparison spaces are fixed before a tower is chosen.
-- Reading measures the smaller fibre. NullTrack is the test on W.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (false)
open import Cubical.Foundations.Pointed using (Pointed₀)
open import ChosenProbe using (c; reads)
open import ProbeWideMark using (W; character)
import EMTrackMark
import ProbePlusMeasurements

module Reading = ProbePlusMeasurements.On c reads using (U⁺; character; project; marked)
open Reading public using (U⁺)
open EMTrackMark.Over.AtTest 58 W character public using () renaming (Null to NullTrack)

open import StableTower public using (T₁₂)
open import StableTower using (x₃)
open import StableProfiles using (P2; P3; R3)
open import AdamsStage using (module State)
import StableTimeline
import TwentyRelativeDomain
import TwentyRelativeStage

-- All comparisons start from the same presentation of the third
-- stage. Y is the next fibre with the fourth-stage entry fixed.
module Over (tower : T₁₂) where
  open StableTimeline.Over tower public using (X₃; o₃)
  open StableTimeline.Over tower using (t₃)

  ready : State.Ready P3 42 X₃ o₃ 32
  ready = fst (snd (snd (x₃ t₃)))

  presented : State.From.Presented P3 42 X₃ o₃ P2 R3 32
  presented = snd (snd (snd (x₃ t₃)))

  open TwentyRelativeStage.At false X₃ o₃ ready presented public using (Realization; Choice)
  Y : Pointed₀
  Y = TwentyRelativeDomain.On.next false X₃ o₃
