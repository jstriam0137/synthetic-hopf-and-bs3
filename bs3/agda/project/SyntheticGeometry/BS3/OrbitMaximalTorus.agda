{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.OrbitMaximalTorus where

-- Specialization to the actual plane vertex of the orbit assembly.  No
-- extra sphere model or fiber witness is supplied by this supplement.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.Pushout as P
import SyntheticGeometry.BS3.OrbitDelooping as Orbit
import SyntheticGeometry.BS3.MaximalTorus as Torus
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)

module Marked {W : Type₁} (A D : W → Type₀)
  (set-A : (w : W) → isSet (A w)) (set-D : (w : W) → isSet (D w)) where
  module Marks = Orbit.MarkedPlane.Marks A D set-A set-D
    using (AxisMarks; DiagonalMarks)

  module Maps (axis-map : Marks.AxisMarks → Plane) (diagonal-map : Marks.DiagonalMarks → Plane)
    (agreement : (w : W) (a : A w) (d : D w) → axis-map (w , a) ≡ diagonal-map (w , d))
    (axis-groupoid : isOfHLevelFun 3 axis-map) (diagonal-groupoid : isOfHLevelFun 3 diagonal-map) where
    module Geometry = Orbit.MarkedPlane.Maps A D set-A set-D axis-map diagonal-map agreement
      axis-groupoid diagonal-groupoid using (Base; Family; geometric-total; total-contractible; module Based)

    module Consequences (contract : isContr Geometry.geometric-total) =
      Torus.PlaneVertex Geometry.Based.Base∙ Geometry.Family (Geometry.total-contractible contract)
        Geometry.Based.fiber-point P.inl refl (λ _ → idEquiv _)
        (substRefl {B = Geometry.Family} {x = Geometry.Based.Base∙ .snd} Geometry.Based.fiber-point)
        using (maximal-torus; torus-fiber; fiber-coordinate)
