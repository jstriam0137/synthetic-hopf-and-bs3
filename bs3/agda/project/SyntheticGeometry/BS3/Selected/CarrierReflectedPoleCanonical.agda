{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedPoleCanonical where

-- The concrete chart's canonical reflected geometry face, retaining
-- the exact source comparison and arbitrary-map Pair naturality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierEdgeProjection as Edge
import SyntheticGeometry.BS3.Selected.CarrierReflectedPoleGeometry as Geometry
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.ReflectedGeometryCanonical as Canonical
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U

module Motion (input : Signed.Info not) (B : Type₀) (k : B) (b : Bool) where
  module F = Fixed.Motion.E input B k using (chart)
  module P = Geometry.Motion.At.P input B k b using (p; r; source; end)
  module G = Geometry.Motion.At input B k b using (Mark; normalized)
  module Out = Edge.Motion.At input B k (J.inl (not b)) using (out-map)
  module Inc = Edge.Motion.At input B k (J.inl b) using (inc-map)

  module At (s : G.Mark) (source : s ≡ P.source ∙ refl) where
    module C = Canonical.Construction (cong F.chart) U.arc (J.inl (not b))
      P.source s source Out.out-map Inc.inc-map P.end
      (Pair.natural F.chart P.p P.r)
      using (simple; normalize)
    normalize : G.normalized s source ≡ C.simple
    normalize = C.normalize
