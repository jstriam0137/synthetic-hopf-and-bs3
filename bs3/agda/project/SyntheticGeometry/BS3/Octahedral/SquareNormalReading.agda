{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SquareNormalReading where

-- Calibrate the full transported code path at each normal vertex to
-- the retained inverse normal-circle chart reading.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.SquareInverseReadback as Inverse
import SyntheticGeometry.BS3.Physical.InverseReadings as Paths
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Octahedral.SquareCodeReadings as ReadingCore
import SyntheticGeometry.BS3.Octahedral.SquareSharedCode as SharedCore
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as N
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Read = ReadingCore.Marked U i d using (value; reading; module First; module Second; module Third)
  module Shared = SharedCore.Marked U i d using (read; code; on-labels; module Labels; module Square; module Sectors)
  module Circle = N.Marked U i d using (equivalence; at-normal; module Relabel)
  module Equator = E.Coordinates U i using (subdivision; module Relabel; module Raw; module Restriction)
  module Rest = Equator.Restriction using (equivalence; relabel-beta; vertex-beta; relabel-vertex; module Labels)
  module Square = Inverse.Subdivision Bool (Signs U i) using (left-retraction)
  small : Bool → Shared.Square.Node
  small b = inr (inl b)
  middle : Bool → Equator.Raw.Node
  middle = λ b → Shared.Labels.nodes .fst (small b)
  zero : Bool → Equator.Raw.ZeroNodes
  zero = λ b → Equator.Raw.node (middle b)
  first-path : (b : Bool) → Equator.subdivision .fst (Circle.Relabel.equivalence .fst (G.vertex (small b)))
    ≡ Equator.subdivision .fst (G.vertex (middle b))
  first-path = λ b → cong (Equator.subdivision .fst) (Circle.Relabel.vertex-beta (small b))
  second-path : (b : Bool) → Equator.subdivision .fst (G.vertex (middle b))
    ≡ Rest.equivalence .fst (G.vertex (zero b))
  second-path = λ b → cong (Rest.equivalence .fst) (Equator.Relabel.vertex-beta (middle b))
  third-path : (b : Bool) → Rest.equivalence .fst (G.vertex (zero b)) ≡ G.vertex (zero b)
  third-path = λ b → Rest.vertex-beta (zero b)
  end : (b : Bool) → Shared.read (Circle.equivalence .fst (Jn.inl b)) ≡ Jn.inl b
  end = λ b → retEq Circle.equivalence (Jn.inl b)
  normal-image : (b : Bool) → Shared.read (G.vertex (zero b)) ≡ Jn.inl b
  normal-image b = cong Shared.read (sym (Circle.at-normal b)) ∙ end b

  abstract
    first : (b : Bool) → Read.First.value-change (small b) ≡ cong Shared.read (sym (first-path b)) ∙ end b
    first b = Paths.remove-loop Shared.read (Equator.subdivision .fst ∘ Circle.Relabel.equivalence .fst)
      (first-path b) (retEq Shared.Square.equivalence (G.vertex (small b))) (Square.left-retraction b) (end b)
    second : (b : Bool) → Read.Second.value-change (middle b) ≡ cong Shared.read (sym (second-path b))
    second b = sym (rUnit (cong Shared.read (sym (second-path b))))
    third : (b : Bool) → Read.Third.value-change (zero b) ≡ cong Shared.read (sym (third-path b))
    third b = Paths.shift Shared.read (Rest.relabel-beta (G.vertex (zero b))) (Rest.vertex-beta (zero b))
      (Rest.Labels.vertex-beta (zero b)) (Rest.relabel-vertex (zero b))
    value-normal : (b : Bool) → Read.value (small b) ≡ normal-image b
    value-normal b = cong₂ _∙_ (third b) (cong₂ _∙_ (second b) (first b))
      ∙ Paths.three Shared.read (first-path b) (second-path b) (third-path b) (end b)
      ∙ cong (λ p → cong Shared.read (sym p) ∙ end b)
          (lUnit (first-path b ∙ second-path b ∙ third-path b))
    code-normal : (b : Bool)
      → Shared.code (zero b) .snd ∙ cong Fan.Coordinates.ray (Shared.on-labels (small b)) ≡ normal-image b
    code-normal b = sym (Read.reading (small b)) ∙ sym (rUnit (Read.value (small b))) ∙ value-normal b
