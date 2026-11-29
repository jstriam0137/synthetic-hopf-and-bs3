{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthFixedReaderImage where

-- Rebase the actual north reader with the same two pole gauges used by
-- its complete cap image. The incoming unit becomes part of the full
-- normalizer face; it is not discarded from the selected comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthImageRoute as Route
import SyntheticGeometry.BS3.Selected.CarrierNorthReaderImage as Reader
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchangeImage as Image
import SyntheticGeometry.BS3.Selected.SquareRebaseAfterGauge as Gauge

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module L = Route.Reading input A B e k
    using (start; finish; inner; module U)
  module U = L.U using (north-tail)
  module R = Reader.Reading input A B e k
    using (source-raw; source-fixed; source; target-fixed; target; after; face; raw;
      image; reader; exact; module M; module I; module F; module Q)
  module M = R.M using (f)
  module I = R.I using (reads)
  module F = R.F using (raw; ImageData; module ImageData)
  module Q = R.Q using (Calibration)

  after : T.map M.f R.source-fixed ≡ R.target-fixed
  after t T.top = I.reads S.north t
  after t T.bottom = I.reads S.south t
  after t T.outgoing = I.reads S.north t
  after t T.incoming = I.reads S.south t
  unit : after ≡ R.after
  unit t j T.top = I.reads S.north j
  unit t j T.bottom = I.reads S.south j
  unit t j T.outgoing = I.reads S.north j
  unit t j T.incoming = rUnit (I.reads S.south) t j
  unit-source : cong (λ p → T.read M.f p (T.change R.source R.raw)) unit
    ≡ U.north-tail
  unit-source = refl

  face : (d : F.ImageData) → Q.Calibration d
    → cong (T.map M.f) R.source ∙ after ≡ refl ∙ R.target d
  face d c = cong (cong (T.map M.f) R.source ∙_) unit
    ∙ R.face d c ∙ lUnit (R.target d)
  image : (d : F.ImageData) → Q.Calibration d
    → L.start ≡ T.change (R.target d) F.raw
  image d c = Image.image M.f R.source (R.target d) refl after
    (face d c) R.raw F.raw (transportRefl F.raw)
  reader : (d : F.ImageData) → Q.Calibration d → L.start ≡ L.finish
  reader d c = image d c ∙ F.ImageData.cell d

  exact : (d : F.ImageData) (c : Q.Calibration d)
    → reader d c ≡ U.north-tail ∙ L.inner d c
  exact d c = cong (_∙ F.ImageData.cell d)
      (Gauge.At.change M.f R.source (R.target d) refl R.raw F.raw
        (transportRefl F.raw) after unit (R.face d c ∙ lUnit (R.target d)))
    ∙ sym (assoc U.north-tail (R.image d c) (F.ImageData.cell d))
    ∙ cong (U.north-tail ∙_) (R.exact d c)
