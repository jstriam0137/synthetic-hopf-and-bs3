{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierPairReflectionPole where

-- Exact pole specialization of the selected pair-reflection proof.
-- The complete equator gauge readbacks will identify these explicit
-- unit readbacks with the projections of the retained relative frame.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierEdgeProjection as Projection
import SyntheticGeometry.BS3.Selected.CarrierPairReflection as Reflection
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.PairReflectionPoleDiagram as D
import SyntheticGeometry.BS3.Selected.PairReflectionPoleAlgebra as Algebra

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module F = Fixed.Motion input B k using (module At; module E)
  module E = Projection.Motion input B k using (module At)

  module At (b : Bool) where
    module P = Reflection.Motion.At input B k (J.inl b)
      using (p; r; mapped; end; image)

    out-map = E.At.out-map (J.inl (not b))
    inc-map = E.At.inc-map (J.inl b)
    out-readback = E.At.outgoing (J.inl (not b)) ∙ sym (rUnit out-map)
    in-readback = E.At.incoming (J.inl b)
      ∙ cong (inc-map ∙_) (sym (rUnit refl)) ∙ sym (rUnit inc-map)

    exact-image : D.Diagram.image P.mapped out-map inc-map P.end
        (Pair.natural F.E.chart P.p P.r)
        (F.At.outgoing (J.inl (not b))) (F.At.incoming (J.inl b))
        (E.At.outgoing (J.inl (not b))) (E.At.incoming (J.inl b))
      ≡ P.image
    exact-image = refl

    unit-reading : P.image ∙ cong (_∙ P.end) in-readback
      ≡ cong (λ u → P.mapped ∙ u ∙ refl) out-readback
        ∙ cong (P.mapped ∙_) (sym (rUnit out-map))
        ∙ Pair.natural F.E.chart P.p P.r
    unit-reading = Algebra.Proof.run P.mapped out-map inc-map P.end
      (Pair.natural F.E.chart P.p P.r)
      (F.At.outgoing (J.inl (not b))) (F.At.incoming (J.inl b))
      (E.At.outgoing (J.inl (not b))) (E.At.incoming (J.inl b))
