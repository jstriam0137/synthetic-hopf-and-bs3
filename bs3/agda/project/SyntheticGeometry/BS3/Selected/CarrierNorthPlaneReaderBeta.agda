{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthPlaneReaderBeta where

-- Exact beta of one concrete plane/read2 composition field, obtained
-- directly from the already checked normalizer witness.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthPlaneDiagram as Data

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) where

  beta : Data.Reading.Diagram.second-image input A B e ≡ Data.Reading.Reader.sequential input A B e
  beta = Data.Reading.Reader.exact input A B e
