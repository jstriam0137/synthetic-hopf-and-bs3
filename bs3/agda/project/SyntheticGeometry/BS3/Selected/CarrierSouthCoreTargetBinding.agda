{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthCoreTargetBinding where

-- Complete original core-to-native target reading versus the common
-- circle/core/chart target datum. All frame coordinates and dependent
-- reader paths are retained while regrouping the exact operations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreRawBinding as Core
import SyntheticGeometry.BS3.Selected.CarrierSouthChartReadingData as Chart
import SyntheticGeometry.BS3.Selected.CarrierEquatorReadingData as Equator
import SyntheticGeometry.BS3.Selected.CarrierSouthFrameReadingData as Frame
import SyntheticGeometry.BS3.Selected.CarrierSouthNativeReadingBinding as Native
import SyntheticGeometry.BS3.Selected.CarrierSouthTargetReadingData as Target
import SyntheticGeometry.BS3.Selected.EulerUniformSquare as U
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.DependentReadingMapMap as MapMap
import SyntheticGeometry.BS3.Selected.DependentReadingMapCompose as MapCompose
import SyntheticGeometry.BS3.Selected.DependentReadingAssociativity as Associate

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Core.Reading input A B e k
    using (SourceFill; first; raw; comparison)
  module R = Chart.Reading input A B e k using (comparison; module E; module Map)
  module E = R.E using (chart)
  module Q = Equator.Motion input B k false
    using (Fill; first; last; normalized; comparison)
  module F = Frame.Reading input A B e k using (Fill; actual; last; comparison)
  module D = Frame.Reading.D input A B e k using (Data; compose)
  module Map = Frame.Reading.Map input A B e k using (map)
  module N = Native.Reading input A B e k using (comparison)
  module S = Target.Reading input A B e k using (source; finish; native; composed)
  module L = U.Longitude A B e using (read2)
  module Iterated = MapMap.Construction C.SourceFill Q.Fill F.Fill
    (T.map E.chart) (T.map L.read2)
    (λ _ → Square.map-square E.chart) (λ _ → Square.map-square L.read2)
    using (composition)
  module Functor = MapCompose.Construction Q.Fill F.Fill (T.map L.read2)
    (λ _ → Square.map-square L.read2) using (composition)
  module Assoc = Associate.Family F.Fill using (associate)

  actual : D.Data S.source S.finish
  actual = D.compose C.raw F.actual
  first = R.Map.map C.first
  mapped-first = Map.map first
  mapped-second = Map.map Q.first
  mapped-normalizer = Map.map Q.last

  comparison : actual ≡ S.composed
  comparison = cong₂ D.compose C.comparison F.comparison
    ∙ cong (λ r → D.compose r (D.compose (Map.map Q.normalized) F.last))
        (Iterated.composition C.first)
    ∙ cong (λ r → D.compose mapped-first (D.compose (Map.map r) F.last)) Q.comparison
    ∙ cong (λ r → D.compose mapped-first (D.compose r F.last))
        (Functor.composition Q.first Q.last)
    ∙ cong (D.compose mapped-first)
        (sym (Assoc.associate mapped-second mapped-normalizer F.last))
    ∙ cong (λ r → D.compose mapped-first (D.compose mapped-second r)) N.comparison
    ∙ Assoc.associate mapped-first mapped-second S.native
    ∙ cong (λ r → D.compose r S.native) (sym (Functor.composition first Q.first))
    ∙ cong (λ r → D.compose (Map.map r) S.native) R.comparison

  projection : fst actual ≡ fst S.composed
  projection = cong fst comparison
