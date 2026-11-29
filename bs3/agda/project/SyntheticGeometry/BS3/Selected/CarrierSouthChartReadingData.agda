{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthChartReadingData where

-- Bind the actual core normalizer's first raw reader to the literal
-- circle/core/chart sequential reading, including the finite-edge eta
-- path and the complete chosen raw cell readers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (false; not)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreRawBinding as Core
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Raw
import SyntheticGeometry.BS3.Selected.CarrierCircleReadingData as Circle
import SyntheticGeometry.BS3.Selected.CarrierEquatorReadingData as Equator
import SyntheticGeometry.BS3.Selected.CarrierReadTotal as Total
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as Square
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.DependentReadingMapComposition as Compose

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Core.Reading input A B e k
    using (SourceFill; source; target; first; module D; module I; module Source)
  module I = C.I using (before)
  module Source = C.Source using (core)
  module R = Raw.Motion input B k false using (first; module E)
  module E = R.E using (chart)
  module Q = Equator.Motion input B k false using (Fill; source; middle; first; module D)
  module Target = Circle.Motion input B k false using (source; target; composed)
  module Map = Data.Mapping C.SourceFill Q.Fill (T.map E.chart)
    (λ _ → Square.map-square E.chart)

  first : C.D.Data C.source C.target
  first = C.D.from-path (Total.actual Source.core R.first)
  first-beta : C.first ≡ first
  first-beta t .fst j T.top = I.before j T.top
  first-beta t .fst j T.bottom = I.before j T.bottom
  first-beta t .fst j T.outgoing = I.before j T.outgoing
  first-beta t .fst j T.incoming = I.before j T.incoming
  first-beta t .snd = snd C.first

  sequential : Q.D.Data Target.source Target.target
  sequential = Q.D.compose (Map.map C.first) Q.first
  module Calculation = Compose.Construction C.SourceFill Q.Fill (T.map E.chart)
    (λ _ → Square.map-square E.chart)
    {x = fst C.source} {y = fst C.target} {z = fst Q.middle}
    (fst first) (fst Q.first) (snd C.source) (snd C.target) (snd Q.middle)
    (snd first) (snd Q.first) using (comparison)

  comparison : sequential ≡ Target.composed
  comparison = cong (λ d → Q.D.compose (Map.map d) Q.first) first-beta
    ∙ Calculation.comparison
