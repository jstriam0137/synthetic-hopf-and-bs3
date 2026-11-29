{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.FlagNormalEndpoints where

-- Actual normal sphere coordinate and its two signed marked endpoints.
-- The endpoint reflection uses the literal finite side calculation and
-- therefore does not require whole-graph antipode naturality.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
import Cubical.HITs.Join as J
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.NormalCoordinateReversal as Finite
import SyntheticGeometry.BS3.Polar.JoinMaps as Join
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.AxisEquatorReadback as Read
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as L
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as N
import SyntheticGeometry.BS3.Octahedral.SquareTriangleSectors as B
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  Sign = Signs U i
  module Labels = L.Marked U i d using (labels; transfer; sides)
  module Normal = B.Marked U i d using (normal-vertex)
  module Circle = N.Marked U i d using (equivalence; at-normal)
  module Raw = E.Coordinates.Raw U i using (node)
  module Reflection = Anti.Signed (Axes U) (Signs U) (signs-locally U)
    using (flip-vertex; antipode-vertex)
  module Reversal = Finite.Coordinates (S.OtherAxis (Axes U) i) Sign (λ j → Signs U (fst j))
    (signs-locally U i) (λ j → signs-locally U (fst j)) Labels.labels Labels.transfer
    using (side-commutes)

  NormalSphere = J.join Bool (J.join Sign Sign)
  post : J.join Sign (AP.axis-equator U i) ≃ NormalSphere
  post = compEquiv (Join.map-equiv (idEquiv Sign) (invEquiv Circle.equivalence)) Join.twist
  normal-sphere : FlagFamily U ≃ NormalSphere
  normal-sphere = compEquiv (AP.coordinate-poles U i) post
  normal-point : Bool → FlagFamily U
  normal-point b = P.realization-vertex (Normal.normal-vertex b)

  private
    edge-vertex : ((j : S.OtherAxis (Axes U) i) → Signs U (fst j)) → S.Incidence.Vertex (Axes U) (Signs U)
    edge-vertex u = inr (inl (i , u))

  normal-circle-recipe : (b : Bool)
    → invEq Circle.equivalence (G.vertex (Raw.node (inr (Labels.sides .fst (inl b))))) ≡ J.inl b
  normal-circle-recipe b = cong (invEq Circle.equivalence) (sym (Circle.at-normal b))
    ∙ retEq Circle.equivalence (J.inl b)

  abstract
    flips-normal : (b : Bool) → Reflection.flip-vertex (Normal.normal-vertex b) ≡ Normal.normal-vertex (not b)
    flips-normal b = cong edge-vertex (Reversal.side-commutes (inl b))
    reflection-normal : (b : Bool) → Anti.reflection U .fst (normal-point b) ≡ normal-point (not b)
    reflection-normal b = Reflection.antipode-vertex (Normal.normal-vertex b)
      ∙ cong P.realization-vertex (flips-normal b)
    reflection-normal-computes : (b : Bool)
      → reflection-normal b ≡ Reflection.antipode-vertex (Normal.normal-vertex b)
        ∙ cong P.realization-vertex (flips-normal b)
    reflection-normal-computes b = refl
    normal-circle-image : (b : Bool)
      → invEq Circle.equivalence (G.vertex (Raw.node (inr (Labels.sides .fst (inl b))))) ≡ J.inl b
    normal-circle-image b = normal-circle-recipe b
    normal-circle-image-computes : (b : Bool)
      → normal-circle-image b ≡ normal-circle-recipe b
    normal-circle-image-computes b = refl
    at-normal : (b : Bool) → normal-sphere .fst (normal-point b) ≡ J.inl b
    at-normal b = cong (post .fst)
        (Read.Coordinates.equatorial U i (Raw.node (inr (Labels.sides .fst (inl b)))))
      ∙ cong (Join.twist .fst ∘ J.inr) (normal-circle-image b)
    at-reflection : (b : Bool) → normal-sphere .fst (Anti.reflection U .fst (normal-point b)) ≡ J.inl (not b)
    at-reflection b = cong (normal-sphere .fst) (reflection-normal b) ∙ at-normal (not b)
