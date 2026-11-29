{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedPoleBindingData where

-- A single common instance of the exact pole binding calculation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierReflectedPoleGeometry as Geometry
import SyntheticGeometry.BS3.Selected.ReflectedPoleBindingCalculation as Calculation
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module F = Fixed.Motion input B k using (module E)
  module L = U.Longitude Real B e using (read; read2; edge)
  module At (b : Bool) where
    module G = Geometry.Motion.At input B k b
      using (actual; equatorial; complete; module P)
    module P = G.P using (source; end)
    module C = Calculation.Construction (cong F.E.chart) U.arc
      (cong L.read2) L.read S.merid L.edge (J.inl (not b)) P.source P.end
