{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.QuaternionicConsequences where

-- Every result below is instantiated at the produced synthetic BS3.
-- This public module has no geometric, cohomological, contractibility,
-- chart-agreement, or delooping parameter.
import SyntheticGeometry.BS3.Octahedral.PolarAgreement as Polar
import SyntheticGeometry.BS3.Octahedral.SupplementsFromAgreement as Supplements

module Construction = Supplements.Construction Polar.agreement using
  (BS3; point; BS3∙; connected; loops-sphere; sphere-to-loops;
   multiply; laws; unit-left; unit-right; reciprocal; inverse-left; inverse-right;
   associator; pentagonator; triangulator; module FiveInputs;
   Fillers; normalized-coherent-fillers; higher; module Rebracketing; rebracketing;
   module Quaternionic; projective-limit; HP∞∙; projective-limit-pointed; quotient; suspended-total;
   cell; fiber-at-point; classifier-connected; truncation-equiv; truncation-map;
   module Plane; module Octonion; module LoopOctonion; module Torus)
open Construction public using
  (BS3; point; BS3∙; connected; loops-sphere; sphere-to-loops;
   multiply; laws; unit-left; unit-right; reciprocal; inverse-left; inverse-right;
   associator; pentagonator; triangulator; module FiveInputs;
   Fillers; normalized-coherent-fillers; higher; module Rebracketing; rebracketing;
   module Quaternionic; projective-limit; HP∞∙; projective-limit-pointed; quotient; suspended-total;
   cell; fiber-at-point; classifier-connected; truncation-equiv; truncation-map;
   module Plane; module Octonion; module LoopOctonion; module Torus)
