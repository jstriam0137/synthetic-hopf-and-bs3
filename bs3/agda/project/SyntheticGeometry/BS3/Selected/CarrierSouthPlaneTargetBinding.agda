{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthPlaneTargetBinding where

-- Bind the actual complete plane/read2 target reading to the common
-- staged target datum. The inserted identity reader is removed by its
-- exact whole-data right unit, preserving the induced frame correction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCircleReadingData as Circle
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetReadingData as Target
import SyntheticGeometry.BS3.Selected.CarrierPlaneRawData as Raw
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.DependentReadingUnits as Units
import SyntheticGeometry.BS3.Selected.DependentReadingMapComposition as Compose

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Circle.Motion input B k false using (Fill; source; target; direct; module D)
  module S = Target.Reading input A B e k using (Fill; source; finish; native; direct)
  module D = Target.Reading.D input A B e k using (Data; compose)
  module M = Target.Reading.M input A B e k using (total; map)
  module P = Raw.Reading input A B e false using (first-reading)
  module I = Pole.Native.Image input B false using (before)
  module C = Raw.Reading input A B e false using (before; reading)
  module L = U.Longitude A B e using (read2)

  first : R.D.Data R.source R.target
  first .fst = I.before
  first .snd = P.first-reading
  first-beta : first ≡ R.direct
  first-beta t .fst i T.top = I.before i T.top
  first-beta t .fst i T.bottom = I.before i T.bottom
  first-beta t .fst i T.outgoing = I.before i T.outgoing
  first-beta t .fst i T.incoming = I.before i T.incoming
  first-beta t .snd = P.first-reading

  raw : D.Data S.source (M.total R.target)
  raw = C.before , C.reading
  module Composition = Compose.Construction R.Fill S.Fill (T.map L.read2)
    (λ _ → Square.map-square L.read2)
    {x = fst R.source} {y = fst R.target} {z = fst (M.total R.target)}
    I.before refl (snd R.source) (snd R.target) (snd (M.total R.target))
    P.first-reading (transportRefl (snd (M.total R.target))) using (comparison)

  raw-to-mapped : raw ≡ M.map R.direct
  raw-to-mapped = sym Composition.comparison
    ∙ Units.Family.right S.Fill (M.map first) ∙ cong M.map first-beta
  actual : D.Data S.source S.finish
  actual = D.compose raw S.native
  comparison : actual ≡ S.direct
  comparison = cong (λ r → D.compose r S.native) raw-to-mapped
  projection : fst actual ≡ fst S.direct
  projection = cong fst comparison
