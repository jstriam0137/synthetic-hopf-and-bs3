{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCoreRawBinding where

-- Remove the inserted identity reader from the actual composed core
-- raw image as a path of complete reading data, with exact unit frame.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanel as Panel
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierNorthCoreRawData as Raw
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.DependentReadingUnits as Units
import SyntheticGeometry.BS3.Selected.DependentReadingMapComposition as Compose

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module P = Panel.Motion input using (n; s)
  module Carrier = Panel.Motion.Draw input using (Carrier)
  module Source = Pole.SourceNorth input using (core)
  module I = Pole.SourceNorth.Image input using (source; target; before)
  module C = Raw.Reading input A B e k using (circle-raw; carrier-raw; first-reading)
  module R = Raw.Reading input A B e k using (before; reading)
  module Actual = Image.Reading input A B e k using (f)

  SourceFrame : Type₀
  SourceFrame = T.Frame {X = Carrier.Carrier} P.n P.s
  SourceFill : SourceFrame → Type₀
  SourceFill = T.Fill
  TargetFrame : Type₀
  TargetFrame = T.Frame {X = S.Susp (S.Susp A)} S.north S.south
  TargetFill : TargetFrame → Type₀
  TargetFill = T.Fill
  module D = Data.Family SourceFill
  module F = Data.Family TargetFill
  module M = Data.Mapping SourceFill TargetFill (T.map Actual.f)
    (λ _ → Square.map-square Actual.f)

  source : D.Total
  source = T.map Source.core (I.source i0) , Square.map-square Source.core C.circle-raw
  target : D.Total
  target = I.target i0 , C.carrier-raw
  first : D.Data source target
  first = I.before , C.first-reading
  raw : F.Data (M.total source) (M.total target)
  raw = R.before , R.reading
  module Composition = Compose.Construction SourceFill TargetFill (T.map Actual.f)
    (λ _ → Square.map-square Actual.f)
    {x = fst source} {y = fst target} {z = fst (M.total target)}
    I.before refl (snd source) (snd target) (snd (M.total target))
    C.first-reading (transportRefl (snd (M.total target))) using (comparison)

  comparison : raw ≡ M.map first
  comparison = sym Composition.comparison ∙ Units.Family.right TargetFill (M.map first)
  projection : fst raw ≡ fst (M.map first)
  projection = cong fst comparison
