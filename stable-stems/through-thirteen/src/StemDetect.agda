{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StemDetect where

-- The detection theorem, the integral charts and suspension maps.
open import KappaSeparation public using (σ²₂; separate; outside)
open import SigmaResidue public using (nonzero; divisible; bracket-zero)
open import SigmaIndivisible public using (indivisible-at)
open import KappaMark public using (κ₂; ModTwo; detects; project)
open import FourteenthDescent public using (onto; doubles)
open import FourteenthOctonion public using (fourth)
open import FourteenthKernel public using (kernel; module Odd)

open import ThirteenLow public using (fifteen-two; sixteen-three; seventeen-four; sixteen-two)
open import ThirteenComplete public using
  (twenty-two-nine; twenty-three-ten; twenty-seven-fourteen; stable; marked; spectrum; in-spectrum)
open import ThirteenUpperCharts public using (twenty-four-eleven; twenty-five-twelve; twenty-six-thirteen)
import ThirteenFirstSuspension
import ThirteenUpperSuspension
import FourteenFirstSuspension
import ThirteenSpectrum
import KappaExtension
