{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BS3Diagonal where

-- The same delooping and torus as the marked octonionic projection.
open import Cubical.Foundations.Prelude
import CayleyDicksonTorusRestriction as R
open import TorusCross public using (T; o; Line; degree; degree-law)
import TorusCross

module B = R.S
open TorusCross.On B.BS3∙ (fst B.Torus.maximal-torus) R.restrict B.loops-sphere public
