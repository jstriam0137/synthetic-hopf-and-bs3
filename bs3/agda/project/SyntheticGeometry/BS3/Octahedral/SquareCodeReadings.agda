{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SquareCodeReadings where

-- Complete, composable vertex readings for the same three source graph
-- changes used by the actual square angular sectors.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.Data.Sigma
import SyntheticGeometry.Cellular.CapGluing as G
import SyntheticGeometry.BS3.Physical.CodePushReading as Reading
import SyntheticGeometry.BS3.Physical.CodeReadings as Paths
import SyntheticGeometry.BS3.Physical.IncidenceFans as Fan
import SyntheticGeometry.BS3.Octahedral.SquareSharedCode as C
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Shared = C.Marked U i d using (read; initial; code; on-labels;
    module Labels; module Square; module Equator; module Rest; module Chart; module Sectors)
  module Labels = Shared.Labels using (nodes; edges; source-square)
  module Square = Shared.Square using (Node; diagram; equivalence)
  module Equator = Shared.Equator using (diagram; subdivision; node-equivalence; dart-equivalence)
  module Rest = Shared.Rest using (raw-diagram; colored-diagram; color-set; edge-equivalence; equivalence; relabel-beta)
  module Chart = Shared.Chart using (target-square)
  module Sector = Shared.Sectors true using (nodes; first-square)
  module First = Reading.Push.Given Square.diagram Equator.diagram Labels.nodes Labels.edges
    Labels.source-square Chart.target-square (Square.equivalence .fst)
    (Shared.read ∘ Equator.subdivision .fst) Shared.initial Sector.first-square
    using (code; labels; value-change; reading-value)
  module Second = Reading.Push.Given Equator.diagram Rest.raw-diagram Equator.node-equivalence Equator.dart-equivalence
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (Shared.read ∘ Equator.subdivision .fst) (Shared.read ∘ Rest.equivalence .fst) First.code (λ x → refl)
    using (code; labels; value-change; reading-value)
  module Third = Reading.Push.Given Rest.raw-diagram Rest.colored-diagram (idEquiv _) Rest.edge-equivalence
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (Shared.read ∘ Rest.equivalence .fst) Shared.read Second.code
    (λ x → cong Shared.read (Rest.relabel-beta x)) using (code; labels; value-change; reading-value)

  value : (v : Square.Node)
    → Shared.read (G.vertex (Sector.nodes .fst v)) ≡ Square.equivalence .fst (G.vertex v)
  value v = Third.value-change (Sector.nodes .fst v)
    ∙ Second.value-change (Labels.nodes .fst v) ∙ First.value-change v
  abstract
    reading : (v : Square.Node) → value v ∙ Shared.initial v .snd
      ≡ Shared.code (Sector.nodes .fst v) .snd ∙ cong Fan.Coordinates.ray (Shared.on-labels v)
    reading v = Paths.compose Fan.Coordinates.ray (Shared.initial v .snd)
      (Second.code (Sector.nodes .fst v) .snd) (Third.code (Sector.nodes .fst v) .snd)
      (Second.value-change (Labels.nodes .fst v) ∙ First.value-change v)
      (Third.value-change (Sector.nodes .fst v))
      (Second.labels (Labels.nodes .fst v) ∙ First.labels v) (Third.labels (Sector.nodes .fst v))
      (Paths.compose Fan.Coordinates.ray (Shared.initial v .snd) (First.code (Labels.nodes .fst v) .snd)
        (Second.code (Sector.nodes .fst v) .snd) (First.value-change v) (Second.value-change (Labels.nodes .fst v))
        (First.labels v) (Second.labels (Labels.nodes .fst v)) (First.reading-value v)
        (Second.reading-value (Labels.nodes .fst v)))
      (Third.reading-value (Sector.nodes .fst v))
