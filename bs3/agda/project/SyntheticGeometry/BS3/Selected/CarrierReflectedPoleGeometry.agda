{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierReflectedPoleGeometry where

-- Read the entire selected constant-coordinate reflected calculation
-- along the original complete equator gauge path, including its Pair
-- face.  The source comparison remains the chosen Geometry.source.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierFixedRead as Fixed
import SyntheticGeometry.BS3.Selected.CarrierEdgeProjection as Edge
import SyntheticGeometry.BS3.Selected.CarrierPairReflection as Reflection
import SyntheticGeometry.BS3.Selected.CarrierPairReflectionEquator as Equator
import SyntheticGeometry.BS3.Selected.CarrierReflectedGeometry as Geometry
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Pair
import SyntheticGeometry.BS3.Selected.ReflectedPoleGeometryCalculation as Calculation
import SyntheticGeometry.BS3.Selected.OuterColumns as O
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U

module Motion (input : Signed.Info not) (B : Type₀) (k : B) where
  module F = Fixed.Motion input B k
    using (module E; module At; equator-outgoing; equator-incoming)
  module E = Edge.Motion input B k using (module At)
  module G = Geometry.Motion input B k using (module At)
  module Source = Panel.Motion input using (reflected-mark)

  module At (b : Bool) where
    module P = Reflection.Motion.At input B k (J.inl b)
      using (p; r; source; mapped; end; image)
    module C = Calculation.Construction (cong F.E.chart) U.arc
      (J.inl (not b)) P.source P.end

    actual : C.Data
    actual .C.Data.outgoing = F.At.outgoing (J.inl (not b))
    actual .C.Data.incoming = F.At.incoming (J.inl b)
    actual .C.Data.pair = P.image

    equatorial : C.Data
    equatorial .C.Data.outgoing = E.At.out-map (J.inl (not b))
    equatorial .C.Data.incoming = E.At.inc-map (J.inl b)
    equatorial .C.Data.pair =
      cong (P.mapped ∙_) (sym (rUnit (E.At.out-map (J.inl (not b)))))
      ∙ Pair.natural F.E.chart P.p P.r

    complete : actual ≡ equatorial
    complete = C.change actual equatorial
      (F.equator-outgoing (not b)) (F.equator-incoming b)
      (Equator.Motion.At.reading input B k b)

    Mark = sym (O.pair P.r P.p) ≡ O.pair P.p P.r
    normalized : (s : Mark) → s ≡ P.source ∙ refl
      → cong (cong F.E.chart) s ∙ C.Data.outgoing equatorial
        ≡ (C.Data.incoming equatorial ∙ P.end) ∙ C.move
    normalized s source = C.image s source equatorial

    reading : (s : Mark) (source : s ≡ P.source ∙ refl)
      → C.image s source actual
          ∙ cong (λ r → (r ∙ P.end) ∙ C.move) (F.equator-incoming b)
        ≡ cong (cong (cong F.E.chart) s ∙_) (F.equator-outgoing (not b))
          ∙ normalized s source
    reading s source = C.reading s source actual equatorial
      (F.equator-outgoing (not b)) (F.equator-incoming b)
      (Equator.Motion.At.reading input B k b)

  module North where
    module A = At true
    actual-image : A.C.image (Source.reflected-mark S.north)
        (G.At.source S.north) A.actual ≡ G.At.image S.north
    actual-image = refl
    normalized = A.normalized (Source.reflected-mark S.north) (G.At.source S.north)
    reading : G.At.image S.north
        ∙ cong (λ r → (r ∙ A.P.end) ∙ A.C.move) (F.equator-incoming true)
      ≡ cong (G.At.mapped S.north ∙_) (F.equator-outgoing false) ∙ normalized
    reading = cong (_∙ cong (λ r → (r ∙ A.P.end) ∙ A.C.move)
        (F.equator-incoming true)) (sym actual-image)
      ∙ A.reading (Source.reflected-mark S.north) (G.At.source S.north)

  module South where
    module A = At false
    actual-image : A.C.image (Source.reflected-mark S.south)
        (G.At.source S.south) A.actual ≡ G.At.image S.south
    actual-image = refl
    normalized = A.normalized (Source.reflected-mark S.south) (G.At.source S.south)
    reading : G.At.image S.south
        ∙ cong (λ r → (r ∙ A.P.end) ∙ A.C.move) (F.equator-incoming false)
      ≡ cong (G.At.mapped S.south ∙_) (F.equator-outgoing true) ∙ normalized
    reading = cong (_∙ cong (λ r → (r ∙ A.P.end) ∙ A.C.move)
        (F.equator-incoming false)) (sym actual-image)
      ∙ A.reading (Source.reflected-mark S.south) (G.At.source S.south)
