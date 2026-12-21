{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module StemBinary where

-- The marked thirteenth stable stem and the next Toda construction.
import StemOnto
open import ThirteenComplete public using
  (αβ; nonzero; onto; stable; marked; spectrum; in-spectrum;
   twenty-two-nine; twenty-three-ten; twenty-seven-fourteen; cone)
import ThirteenSpectrum
import KappaConstruction
module Kappa = KappaConstruction.Construction onto
open import KappaMark public using (ModTwo; κ₂; detects)
import JamesMuPoint
import RimBinarySize
