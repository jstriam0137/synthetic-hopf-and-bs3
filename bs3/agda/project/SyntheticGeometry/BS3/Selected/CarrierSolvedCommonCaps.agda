{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSolvedCommonCaps where

-- Reconstruct the entire chosen common marking and complete cap image
-- from both H-aware outgoing gauges, preserving the fixed target caps.
-- This separate candidate does not alter the production comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCommonGaugeReconstruction as Reconstruct
import SyntheticGeometry.BS3.Selected.CarrierOutgoingSolutions as Solutions

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Reconstruct.Reading input A B e k
    using (first; last; module Target; module Given)
  module S = Solutions.Reading input A B e k using (gauge)
  choice : (b : Bool) → R.first b ∙ R.last b ≡ R.Target.reads b
  choice true = S.gauge true
  choice false = S.gauge false
  module Complete = R.Given choice
    using (marking-comparison; circle-composition; complete-image)
