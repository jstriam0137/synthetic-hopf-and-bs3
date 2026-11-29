{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Closed where

-- Public closed BS3 construction and its native consequences.
open import SyntheticGeometry.BS3.SyntheticS3Delooping public
open import SyntheticGeometry.BS3.QuaternionicConsequences public using
  (multiply; laws; unit-left; unit-right; reciprocal;
   inverse-left; inverse-right; associator; pentagonator; triangulator;
   module FiveInputs; Fillers; normalized-coherent-fillers; higher;
   module Rebracketing; rebracketing;
   module Quaternionic; projective-limit; HP∞∙; projective-limit-pointed; quotient; suspended-total;
   cell; fiber-at-point; classifier-connected; truncation-equiv; truncation-map;
   module Plane; module Octonion; module LoopOctonion; module Torus)
