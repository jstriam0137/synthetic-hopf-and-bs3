{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemFull where

-- The two axes, the full relative calculation and the marked image.
import StemRim
open import FibreSeventeen public using (Covers; cover)
open import AlphaBetaSubgroup public using (αβ; nonzero; five; six; seven;
  module OnFive; module OnSix; module OnSeven; module StableAxis;
  coefficient; factor; marked)
open import ThirteenAlphaBeta public using (three)

-- The scalar on spheres which still has to be evaluated.
import ChangScalar
import ChangRimLetter
