{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedPoleMappedFace where

-- The concrete reflected binding as a mapped source/Pair face with
-- its prescribed native edge change, uniformly at both poles.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierEdgeProjection as Edge
import SyntheticGeometry.BS3.Selected.CarrierReflectedPoleGeometry as Geometry
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.ReflectedBindingCanonical as Tail
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Motion (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) (b : Bool) where
  module F = Fixed.Motion.E input B k using (chart)
  module P = Geometry.Motion.At.P input B k b using (p; r; source; end)
  module G = Geometry.Motion.At input B k b using (Mark)
  module Out = Edge.Motion.At input B k (J.inl (not b)) using (out-map)
  module Inc = Edge.Motion.At input B k (J.inl b) using (inc-map)
  module L = U.Longitude Real B e using (read; read2; edge)

  module At (s : G.Mark) (source : s ≡ P.source ∙ refl) where
    module Calculation = Tail.Construction (cong F.chart) U.arc
      (cong L.read2) L.read S.merid L.edge (J.inl (not b)) P.source s source
      Out.out-map Inc.inc-map P.end (Pair.natural F.chart P.p P.r)
      using (simple; normalize)
