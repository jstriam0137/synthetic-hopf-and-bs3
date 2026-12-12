{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierPoleNormalizationUnit where

-- Exact unit normal forms of the actual pole normalization.  The leading
-- constant transport is the same transportRefl retained by the complete
-- cap-data projection, and the incoming right unit remains explicit.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
import SyntheticGeometry.BS3.Selected.SquareEdges as E
import SyntheticGeometry.BS3.Selected.SquareNormalizeUnit as Unit
import SyntheticGeometry.BS3.Selected.TransportReflNaturality as Hold

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module M = Image.Reading input A B e k
    using (f; module Source; normalized-cell; image-cell)
  module I = Induced.Reading input A B e k using (reads; image)

  private
    north-raw = R.map-square M.f (M.Source.panel .fst S.north)
    south-raw = R.map-square M.f (M.Source.panel .fst S.south)
    pn = I.reads S.north
    ps = I.reads S.south

  north-tail : E.change pn ps pn ps north-raw ≡ E.change pn ps pn (ps ∙ refl) north-raw
  north-tail i = E.change pn ps pn (rUnit ps i) north-raw
  south-tail : E.change pn ps ps pn south-raw ≡ E.change pn ps ps (pn ∙ refl) south-raw
  south-tail i = E.change pn ps ps (rUnit pn i) south-raw

  north : M.normalized-cell S.north
    ≡ transportRefl (I.image .fst S.north) ∙ M.image-cell S.north ∙ north-tail
  north = cong (cong Hold.hold (M.image-cell S.north) ∙_)
      (Unit.At.partial-right pn ps pn ps north-raw)
    ∙ assoc (cong Hold.hold (M.image-cell S.north))
      (transportRefl (E.change pn ps pn ps north-raw)) north-tail
    ∙ cong (_∙ north-tail) (Hold.natural (M.image-cell S.north))
    ∙ sym (assoc (transportRefl (I.image .fst S.north)) (M.image-cell S.north) north-tail)

  south : M.normalized-cell S.south
    ≡ transportRefl (I.image .fst S.south) ∙ M.image-cell S.south ∙ south-tail
  south = cong (cong Hold.hold (M.image-cell S.south) ∙_)
      (Unit.At.partial-right pn ps ps pn south-raw)
    ∙ assoc (cong Hold.hold (M.image-cell S.south))
      (transportRefl (E.change pn ps ps pn south-raw)) south-tail
    ∙ cong (_∙ south-tail) (Hold.natural (M.image-cell S.south))
    ∙ sym (assoc (transportRefl (I.image .fst S.south)) (M.image-cell S.south) south-tail)
