{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthCoreCommon where

-- Put the exact core composition over the common circle reading.  The
-- complete path diagram is consumed through named record fields.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Susp as Susp
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.CarrierNorthFrameImage as Frame
import SyntheticGeometry.BS3.Selected.CarrierNorthImageEquator as Equator
import SyntheticGeometry.BS3.Selected.CarrierNorthCorePasting as Pasting
import SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps as Steps
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.PathImageDiagram as P
import SyntheticGeometry.BS3.Selected.PathImageDiagramCommon as Common

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module F = Frame.Reading input A B e k using (ImageData)
  module Q = Equator.Reading input A B e k using (Calibration)
  module S = Steps.Reading input A B e k using (core-gauge; module NorthCore)
  module Fixed = S.NorthCore using (sequential; raw)

  common : Canonical.SquareAt {A = A} Susp.north
  common = E.change (S.core-gauge true i1) (S.core-gauge false i1)
    (S.core-gauge true i1) (S.core-gauge false i1) Fixed.raw
  gauge : Fixed.sequential i1 ≡ common
  gauge t = E.change (S.core-gauge true t) (S.core-gauge false t)
    (S.core-gauge true t) (S.core-gauge false t) Fixed.raw
  core : Fixed.sequential i0 ≡ common
  core = Fixed.sequential ∙ gauge

  module At (d : F.ImageData) (c : Q.Calibration d) where
    data′ : P.Pasting
    data′ = Pasting.Reading.data′ input A B e k d c
    new-exact : P.Pasting.sequential data′ ≡ Fixed.sequential
    new-exact = refl
    direct : common ≡ P.Pasting.final-end data′
    direct = Common.Source.direct data′ gauge
    comparison : P.Pasting.second′ data′ ∙ P.Pasting.tail data′
      ≡ sym (cong (P.Pasting.send data′) (P.Pasting.first′ data′)) ∙ core ∙ direct
    comparison = Common.Source.comparison data′ gauge
      ∙ cong (λ p → sym (cong (P.Pasting.send data′) (P.Pasting.first′ data′))
        ∙ (p ∙ gauge) ∙ direct) new-exact
