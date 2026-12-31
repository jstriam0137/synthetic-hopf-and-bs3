{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ChosenElevenLetters where

-- The spherical integral cup fixes both the James map and its agreement.
open import Cubical.Foundations.Prelude
open import ElevenLetterColumns using (encode; one; u; letter; James; Agreement)
import SphericalJamesCup

selected : Σ[ h ∈ James ] Agreement h
selected = SphericalJamesCup.At.selected 9 encode one u letter

h : James
h = fst selected

agreement : Agreement h
agreement = snd selected
