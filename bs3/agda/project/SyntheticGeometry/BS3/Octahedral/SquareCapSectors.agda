{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SquareCapSectors where

-- Coherent angular sectors on the exact old axial equator. Every stage
-- transports the whole sector along the existing graph relabelling.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; not)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.Join as J
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as N
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as L
import SyntheticGeometry.BS3.Octahedral.SquareTriangleSectors as Normal
import SyntheticGeometry.BS3.Physical.SquareSubdivision as Sub
import SyntheticGeometry.BS3.Physical.SquareAngularSector as Basic
import SyntheticGeometry.BS3.Physical.AngularSector as A

module Marked (U : Base) (i : Axes U) (d : Diagonals U) (b : Bool) where
  module Labels = L.Marked U i d using (nodes; edges; source-square)
  module Square = Sub.Subdivision Bool (Signs U i) using (Node; diagram; equivalence)
  module Equator = E.Coordinates U i using
    (diagram; subdivision; node-equivalence; dart-equivalence)
  module Raw = E.Coordinates.Raw U i using (ZeroNodes)
  module Rest = E.Coordinates.Restriction U i using
    (raw-diagram; colored-diagram; color-set; edge-equivalence; equivalence; relabel-beta)
  module Chart = N.Marked U i d using (equivalence; target-square; module Relabel)
  module Small = Basic.Square (Signs U i) b using (sector; Member; allowed)

  first-square : (x : Sub.Subdivision.Graph Bool (Signs U i))
    → invEq Chart.equivalence (Equator.subdivision .fst (Chart.Relabel.equivalence .fst x))
      ≡ Square.equivalence .fst x
  first-square x = sym (cong (invEq Chart.equivalence)
      (cong (Equator.subdivision .fst ∘ Chart.Relabel.equivalence .fst) (retEq Square.equivalence x)))
    ∙ retEq Chart.equivalence (Square.equivalence .fst x)

  module FirstStep = A.Push Square.diagram Equator.diagram Labels.nodes Labels.edges
    Labels.source-square Chart.target-square (Square.equivalence .fst)
    (invEq Chart.equivalence ∘ Equator.subdivision .fst) (J.inl b) Small.sector
    using (module Given)
  module First = FirstStep.Given first-square using (sector; put)

  module SecondStep = A.Push Equator.diagram Rest.raw-diagram Equator.node-equivalence Equator.dart-equivalence
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (invEq Chart.equivalence ∘ Equator.subdivision .fst)
    (invEq Chart.equivalence ∘ Rest.equivalence .fst) (J.inl b) First.sector
    using (module Given)
  module Second = SecondStep.Given (λ x → refl) using (sector; put)

  module ThirdStep = A.Push Rest.raw-diagram Rest.colored-diagram (idEquiv _) Rest.edge-equivalence
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (invEq Chart.equivalence ∘ Rest.equivalence .fst)
    (invEq Chart.equivalence) (J.inl b) Second.sector
    using (module Given)
  module Third = ThirdStep.Given
    (λ x → cong (invEq Chart.equivalence) (Rest.relabel-beta x)) using (sector; put)

  sector = Third.sector
  nodes : Square.Node ≃ Raw.ZeroNodes
  nodes = compEquiv Labels.nodes Equator.node-equivalence
  put : (v : Square.Node) → Small.Member v → A.member sector (nodes .fst v)
  put v h = Third.put (nodes .fst v) (Second.put (Labels.nodes .fst v) (First.put v h))

  excluded-geometry : (nodes .fst (inr (inl (not b)))) .fst ≡ Normal.Marked.normal-vertex U i d (not b)
  excluded-geometry = refl

  normal-by-geometry : (v : Raw.ZeroNodes)
    → ¬ (v .fst ≡ Normal.Marked.normal-vertex U i d (not b)) → A.member sector v
  normal-by-geometry v avoids = subst (A.member sector) (secEq nodes v)
    (put (invEq nodes v) (Small.allowed (invEq nodes v)
      (λ p → avoids (cong fst (sym (secEq nodes v) ∙ cong (nodes .fst) p) ∙ excluded-geometry))))
