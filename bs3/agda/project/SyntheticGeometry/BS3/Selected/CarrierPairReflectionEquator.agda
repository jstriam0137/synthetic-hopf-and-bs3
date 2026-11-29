{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierPairReflectionEquator where

-- The selected pair image is read against the projections of the
-- original complete equator frame.  Both projections retain their
-- exact higher unit witnesses before the pole algebra is applied.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierEdgeProjection as Projection
import SyntheticGeometry.BS3.Selected.CarrierPairReflection as Reflection
import SyntheticGeometry.BS3.Selected.CarrierPairReflectionPole as Pole
import SyntheticGeometry.BS3.Selected.CarrierEquatorGaugeUnits as Units
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module F = Fixed.Motion input B k
    using (module E; equator-outgoing; equator-incoming)
  module E = Projection.Motion input B k using (module At)

  module At (b : Bool) where
    module P = Reflection.Motion.At input B k (J.inl b)
      using (p; r; mapped; end; image)
    module U = Pole.Motion.At input B k b
      using (out-map; out-readback; in-readback; unit-reading)

    reading : P.image ∙ cong (_∙ P.end) (F.equator-incoming b)
      ≡ cong (λ u → P.mapped ∙ u ∙ refl) (F.equator-outgoing (not b))
        ∙ cong (P.mapped ∙_) (sym (rUnit U.out-map))
        ∙ Pair.natural F.E.chart P.p P.r
    reading = cong (λ u → P.image ∙ cong (_∙ P.end) u)
        (Units.Motion.incoming input B k b)
      ∙ U.unit-reading
      ∙ cong (λ u → cong (λ v → P.mapped ∙ v ∙ refl) u
          ∙ cong (P.mapped ∙_) (sym (rUnit U.out-map))
          ∙ Pair.natural F.E.chart P.p P.r)
        (sym (Units.Motion.outgoing input B k (not b)))
