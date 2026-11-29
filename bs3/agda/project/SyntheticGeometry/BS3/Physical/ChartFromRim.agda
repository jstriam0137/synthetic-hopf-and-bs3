{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Physical.ChartFromRim where

-- A rim and meridian calculation identifies a drawing with the actual
-- cap chart.  The equatorial marked-point equation is retained.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.CapCone as Cone
import SyntheticGeometry.BS3.Physical.CapCells as C
import SyntheticGeometry.BS3.Physical.CapChartCalibration as Calibration
import SyntheticGeometry.BS3.Physical.RegionalChart as Regional
import SyntheticGeometry.BS3.Physical.RimTransfer as Transfer
import SyntheticGeometry.BS3.Physical.SortedRim as Rim
import SyntheticGeometry.BS3.Physical.EquivLift as L

module Chart {ℓ ℓY : Level} {S V E : Type ℓ} {Y : Type ℓY}
  (l r : E → V) (X D : S → Type ℓ) (a b : (s : S) → D s → V ⊎ X s) where
  module Caps = G.FilteredCaps l r X D a b
    using (Equator; CapGraph; cap-equator; include-cap-graph; module Cap; module Whole; module CapFamily)
  module Cell = C.Chart l r X D a b
    using (read-equiv; read; read-cap; collapsed-graph; collapse-cap; module Faces)
  module Boundary = Rim.Geometry l r X D a b
    using (rim; part; outside; inside; included; seam)
  module Collapse = Cone.Family Caps.CapGraph Caps.cap-equator using (cone; module Comparison)

  module Drawing (post : Jn.join S Caps.Equator → Y) (f : Caps.Whole.Union → Y)
    (radial : (s : S) (z : Caps.Cap.Union s) → f (Caps.include-cap-graph s z) ≡ post (Jn.inl s))
    (h : (q : Caps.Equator) → f (Boundary.rim q) ≡ post (Jn.inr q))
    (m : (s : S) (q : Caps.Equator)
      → cong f (sym (Boundary.included s q)) ∙ radial s (Boundary.part s q)
        ≡ h q ∙ cong post (sym (Jn.push s q))) where
    module Region = Regional.Sorted Caps.CapGraph Caps.cap-equator Caps.Cap.Union
      Cell.read-equiv Caps.Cap.filter-graph Caps.include-cap-graph Cell.read-cap post f radial
      using (radius; module Compare)
    module Equator = Transfer.Region.Boundary Caps.CapGraph Caps.cap-equator Caps.Cap.Union
      Cell.read-equiv Caps.Cap.filter-graph Caps.include-cap-graph Cell.read-cap post f radial
      Boundary.rim Boundary.part Boundary.outside Boundary.inside Boundary.included Boundary.seam h m
      using (angular; meridian)
    module Compare = Region.Compare Equator.angular Equator.meridian using (on-graph; on-region)
    module LiftComparison = L.Comparison Cell.read-equiv f (post ∘ Collapse.cone)
      using (observed; at-location)
    module Local = Collapse.Comparison post LiftComparison.observed
      Equator.angular Region.radius Equator.meridian using (compare)

    graph-on-rim : (q : Caps.Equator)
      → Compare.on-graph (Boundary.rim q) ∙ cong post (cong Collapse.cone (Boundary.outside q)) ≡ h q
    graph-on-rim q = LiftComparison.at-location Local.compare (Boundary.rim q)
      (Caps.CapFamily.equator q) (Boundary.outside q) (h q) refl

    module Faces (T : S → Type ℓ) (Z : Type₀)
      (boundary : (s : S) → T s × Z → Caps.Cap.Union s)
      (center : S → Y)
      (rs : (s : S) (z : Caps.Cap.Union s) → f (Caps.include-cap-graph s z) ≡ center s)
      (at-pole : (s : S) → center s ≡ post (Jn.inl s))
      (joins : (s : S) (z : Caps.Cap.Union s) → rs s z ∙ at-pole s ≡ radial s z) where
      module Literal = Cell.Faces T Z boundary using (attach-chart; module Drawing)
      module Draw = Literal.Drawing post f center rs using (drawing; module Comparison)
      module Comparison = Draw.Comparison Compare.on-graph at-pole
        (λ s z → joins s z ∙ sym (Compare.on-region s z)) using (compare; graph-beta)
      module Raw = G.FilteredCaps.RawFaces l r X D a b T Z boundary
        using (RawCap; RawTotal; raw-polar-chart)
      module Calibrate = Calibration.Chart l r X D a b T Z boundary using (normalization)

      compare : (disks : (s : S) → isContr (Raw.RawCap s)) (x : Raw.RawTotal)
        → Draw.drawing x ≡ post (Raw.raw-polar-chart disks .fst x)
      compare disks x = Comparison.compare x ∙ cong post (sym (Calibrate.normalization disks x))

      on-equator : (disks : (s : S) → isContr (Raw.RawCap s)) (q : Caps.Equator)
        → Raw.raw-polar-chart disks .fst (P.inl (Boundary.rim q)) ≡ Jn.inr q
      on-equator disks q = Calibrate.normalization disks (P.inl (Boundary.rim q))
        ∙ cong Collapse.cone (Boundary.outside q)

      private
        cancel-middle : {a b c d : Y} (p : a ≡ b) (q : c ≡ b) (r : b ≡ d)
          → (p ∙ sym q) ∙ (q ∙ r) ≡ p ∙ r
        cancel-middle p q r = sym (assoc p (sym q) (q ∙ r))
          ∙ cong (p ∙_) (assoc (sym q) q r ∙ cong (_∙ r) (lCancel q) ∙ sym (lUnit r))

      marked-equator : (disks : (s : S) → isContr (Raw.RawCap s)) (q : Caps.Equator)
        → compare disks (P.inl (Boundary.rim q)) ∙ cong post (on-equator disks q) ≡ h q
      marked-equator disks q = cong (_∙_ (compare disks (P.inl (Boundary.rim q))))
          (cong-∙ post (Calibrate.normalization disks (P.inl (Boundary.rim q)))
            (cong Collapse.cone (Boundary.outside q)))
        ∙ cancel-middle (Compare.on-graph (Boundary.rim q))
            (cong post (Calibrate.normalization disks (P.inl (Boundary.rim q))))
            (cong post (cong Collapse.cone (Boundary.outside q)))
        ∙ graph-on-rim q
