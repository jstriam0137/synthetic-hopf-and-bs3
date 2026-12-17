{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenAtThree where

-- Entry point for the eleventh stem at three.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm; π-comm)
open import StableStems.Range using (module Stem)
import SpectrumCharts as Sections
import ThreeOnThree
import ElevenCubic
import ElevenPrimary
import ElevenLower
import ElevenBottom

module OnThree where
  open ThreeOnThree public
module Cubic where
  open ElevenCubic public
module Bottom where
  open ElevenBottom public
module Lifted where
  open ElevenPrimary public
open ElevenLower public using (at-five; module OnSeven; module OnNine; module OnEleven)

module Stable (k : ℕ) = ElevenLower.To
  (π'-comm (k + 22) {A = S₊∙ (Stem.dimension 11 k)}) (Stem.stabilize 11 k)

module Spectrum (k : ℕ) = ElevenLower.To {G = Sections.G 11 k} (π-comm 9)
  (Sections.from-base 11 k)
