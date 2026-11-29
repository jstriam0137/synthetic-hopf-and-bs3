{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Octahedral.SquareSharedCode where

-- One shared vertex code on the exact axial equator, with the complete
-- sector calibration for both normal endpoints. All three graph changes
-- are the same retained univalent changes used by SquareCapSectors.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma
import Cubical.HITs.Join as Jn
import SyntheticGeometry.BS3.Cellular.GraphRelabelling as R
import SyntheticGeometry.BS3.Physical.SharedAngularCode as C
import SyntheticGeometry.BS3.Physical.SquareSubdivision as Sub
import SyntheticGeometry.BS3.Physical.SquareAngularSector as Basic
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates
open import SyntheticGeometry.BS3.Octahedral.Orbits using (Diagonals)
import SyntheticGeometry.BS3.Octahedral.AxisEquator as E
import SyntheticGeometry.BS3.Octahedral.FlagNormalChart as N
import SyntheticGeometry.BS3.Octahedral.FlagNormalLabels as L
import SyntheticGeometry.BS3.Octahedral.SquareCapSectors as Sector

module Marked (U : Base) (i : Axes U) (d : Diagonals U) where
  module Labels = L.Marked U i d using (nodes; edges; source-square)
  module Square = Sub.Subdivision Bool (Signs U i) using (Node; diagram; equivalence)
  module Equator = E.Coordinates U i using (diagram; subdivision; node-equivalence; dart-equivalence)
  module Rest = E.Coordinates.Restriction U i using
    (raw-diagram; colored-diagram; color-set; edge-equivalence; equivalence; relabel-beta)
  module Chart = N.Marked U i d using (equivalence; target-square)
  module Sectors (b : Bool) = Sector.Marked U i d b using (sector; nodes; first-square)
  read = invEq Chart.equivalence
  initial : C.Code Square.diagram (Square.equivalence .fst)
  initial (inl (b , x)) = inr x , refl
  initial (inr (inl b)) = inl b , refl
  initial (inr (inr x)) = inr x , refl
  initial-valid : (b : Bool) → C.Valid Square.diagram (Square.equivalence .fst) initial b (Basic.Square.sector (Signs U i) b)
  initial-valid b (inl (k , x)) m = m , sym (rUnit (Jn.push b x))
  initial-valid b (inr (inl k)) m = m , sym (rUnit (cong Jn.inl m))
  initial-valid b (inr (inr x)) m = m , sym (rUnit (Jn.push b x))

  module FirstStep = C.Push Square.diagram Equator.diagram Labels.nodes Labels.edges
    Labels.source-square Chart.target-square (Square.equivalence .fst)
    (read ∘ Equator.subdivision .fst) initial using (module Given)
  module First = FirstStep.Given (Sectors.first-square true) using (code; labels; module Sector)
  module SecondStep = C.Push Equator.diagram Rest.raw-diagram Equator.node-equivalence Equator.dart-equivalence
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (read ∘ Equator.subdivision .fst) (read ∘ Rest.equivalence .fst) First.code using (module Given)
  module Second = SecondStep.Given (λ x → refl) using (code; labels; module Sector)
  module ThirdStep = C.Push Rest.raw-diagram Rest.colored-diagram (idEquiv _) Rest.edge-equivalence
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (λ e → Σ≡Prop (λ v → Rest.color-set _ _) refl)
    (read ∘ Rest.equivalence .fst) read Second.code using (module Given)
  module Third = ThirdStep.Given (λ x → cong read (Rest.relabel-beta x)) using (code; labels; module Sector)
  code : C.Code Rest.colored-diagram read
  code = Third.code

  module Calibrated (b : Bool) where
    module FirstSector = Sector.Marked.First U i d b using (sector)
    module SecondSector = Sector.Marked.Second U i d b using (sector)
    first-valid = First.Sector.valid b (Basic.Square.sector (Signs U i) b) (initial-valid b)
    second-valid = Second.Sector.valid b FirstSector.sector first-valid
    valid : C.Valid Rest.colored-diagram read code b (Sectors.sector b)
    valid = Third.Sector.valid b SecondSector.sector second-valid
  valid : (b : Bool) → C.Valid Rest.colored-diagram read code b (Sectors.sector b)
  valid = Calibrated.valid
  on-labels : (v : Square.Node) → code (Sectors.nodes true .fst v) .fst ≡ initial v .fst
  on-labels v = Third.labels (Sectors.nodes true .fst v)
    ∙ Second.labels (Labels.nodes .fst v) ∙ First.labels v
