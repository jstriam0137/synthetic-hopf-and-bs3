{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierProfileCriterion where

-- Final assembly at the exact selected target.  The unfilled geometric
-- obligations remain visible as north/reflection mark bindings and the
-- two complete target-cap comparisons.  This is a criterion, not the
-- parameter-free CarrierProfile producer.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
open import SyntheticGeometry.BS3.Selected.Circle using (Real)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierEndpointBindings as Endpoints
import SyntheticGeometry.BS3.Selected.CarrierReflectedBinding as Reflection
import SyntheticGeometry.BS3.Selected.CarrierDirectLongitude as Direct
import SyntheticGeometry.BS3.Selected.CarrierGluing as Gluing
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.BRLongitudePanel as BR
import SyntheticGeometry.BS3.Selected.EulerUniformSpecialization as Actual
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval)

module Source = Panel.Motion Signed.literal-input
module Geometry (k : Real) = Image.Reading Signed.literal-input Real Real (idEquiv Real) k
module Reading (k : Real) = Induced.Reading Signed.literal-input Real Real (idEquiv Real) k
module Endpoint (k : Real) = Endpoints.Reading Signed.literal-input Real Real (idEquiv Real) k

NorthBinding : Real → Type₀
NorthBinding k = cong (cong (Geometry.f k)) Source.north-mark
  ∙ Reading.reads k S.north ≡ Geometry.At.north k S.north

ReflectedBinding : Real → Type₀
ReflectedBinding k = (i : Interval)
  → cong (cong (Geometry.f k)) (Source.reflected-mark i)
      ∙ Geometry.final-read k i ≡ Geometry.At.incoming k i

module FromMarks (north : (k : Real) → NorthBinding k)
  (reflected : (k : Real) → ReflectedBinding k) where
  module ImageAt (k : Real) = Geometry.Bindings k (north k) (Endpoint.south k) (reflected k)
  module Cone = Gluing.FromCone Source.Draw.carrier-contractible Source.leg Source.panel

  reading : (k : Real) → Cone.Reading k
  reading k = Reading.reading k

  cell-image : (k : Real) (i : Interval)
    → Canonical.Send.normalize k (Source.Read.action (reading k) Source.panel) .fst i
      ≡ Direct.direct (Canonical.chamber k i)
  cell-image k i = ImageAt.image k i ∙ Direct.Hemisphere.image-to-longitude k i

  module Complete = Cone.Images reading Direct.direct cell-image
  NorthMatching : Type₀
  NorthMatching = (k : Real) → Complete.cap-north k ≡ Complete.cap-north S.north
  SouthMatching : Type₀
  SouthMatching = (k : Real) → Complete.cap-south k ≡ Complete.cap-south S.north

  profile-from-caps : NorthMatching → SouthMatching → BR.marked ≡ Actual.actual-longitude
  profile-from-caps n s = Complete.Matching.compare n s ∙ funExt Direct.to-actual

-- All geometric mark arguments are now supplied by checked producers.
-- The two remaining arguments retain equality of the complete cap paths.
module Concrete = FromMarks (λ k → Endpoint.north k)
  (λ k → Reflection.Reading.reflected Signed.literal-input Real Real (idEquiv Real) k)

