{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Polar.PolygonCertificate where

-- A signed polygon reading packages the retained polar chart, its
-- complete anchored cocycle, and the canonical two-mark normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.ProjectivePlane using (TwoPointSets)
open import SyntheticGeometry.BS3.Polar.Base
import SyntheticGeometry.BS3.Polar.PolygonSemicircles as Polygon
import SyntheticGeometry.BS3.Polar.SignedSphereNormalization as Sphere
import SyntheticGeometry.BS3.Polar.SemicircleChartLaw as Law
import SyntheticGeometry.BS3.Polar.CalibratedAgreement as Agreement

module Chart (T : TwoPointSets) (C : Type₀) (a : C → C)
  (arc : (s : T .fst) (y : C) → y ≡ a y)
  (tour : Polygon.Arcs.Tour T C a arc)
  (j : J.join Bool (T .fst) ≃ C) (perm : T .fst ≃ T .fst)
  (south-path : a (j .fst (J.inl true)) ≡ j .fst (J.inl false))
  (halves : (s : T .fst) → arc s (j .fst (J.inl true)) ∙ south-path
    ≡ cong (j .fst) (J.push true (perm .fst s) ∙ sym (J.push false (perm .fst s))))
  {X : Type₀} (r : X → X) (cap : X ≃ J.join (T .fst) C)
  (comm : (x : X) → cap .fst (r x) ≡ J.join→ (polar-swap T .fst) a (cap .fst x))
  (src : Bool → X) (move : r (src true) ≡ src false) (connected : isConnected 3 X)
  (positive : cap .fst (src true) ≡ J.inr (j .fst (J.inl true)))
  (negative : cap .fst (src false) ≡ J.inr (a (j .fst (J.inl true))))
  (square : cong (cap .fst) move ∙ negative
    ≡ comm (src true) ∙ cong (J.join→ (polar-swap T .fst) a) positive) where

  module P = Polygon.Arcs T C a arc using (tour-circle; module WithTour)
  module W = P.WithTour tour using (polygon-chart; polygon-north; polygon-south; polygon-polar-chart)
  module A = Agreement.Construction r src move connected using (Maps; Certificate)
  module L = Law.Chart T C (P.tour-circle tour) a
    W.polygon-chart W.polygon-north W.polygon-south r cap comm src move connected
    (j .fst (J.inl true)) positive negative square
    using (marked; action; anchored; presents-chart)
  module N = Sphere.Normalize T C a arc tour j perm south-path halves cap src positive negative
    using (geometric; normalized; normalize)

  actual : PolarChart X r
  actual = W.polygon-polar-chart X r cap comm

  certificate : A.Certificate actual
  certificate .A.Certificate.marked = L.marked
  certificate .A.Certificate.action = L.action
  certificate .A.Certificate.anchored = L.anchored
  certificate .A.Certificate.presents = L.presents-chart

  normalized : A.Maps
  normalized = N.normalized

  normalize : A.Certificate.marked certificate ≡ normalized
  normalize = N.normalize
