{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierHemisphereImage where

-- A concrete image theorem for each selected geometric hemisphere.
-- Every geometric mark is supplied here.  The caps below are retained
-- as actual paths; uniformity of those two paths is a separate theorem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPanelImage as Image
import SyntheticGeometry.BS3.Selected.CarrierInducedReading as Induced
import SyntheticGeometry.BS3.Selected.CarrierEndpointBindings as Endpoints
import SyntheticGeometry.BS3.Selected.CarrierReflectedBinding as Reflected
import SyntheticGeometry.BS3.Selected.CanonicalPanel as Canonical
import SyntheticGeometry.BS3.Selected.RelativeSquareMap as R
open import SyntheticGeometry.BS3.Selected.BRLongitudeHemisphere using (Interval)

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module M = Image.Reading input A B e k
  module I = Induced.Reading input A B e k
  module E = Endpoints.Reading input A B e k
  module F = Reflected.Reading input A B e k
  module Bound = M.Bindings E.north E.south F.reflected

  source = Canonical.Send.normalize (invEq e k) I.image

  image : (i : Interval) → source .fst i ≡ M.At.native i
  image = Bound.image

  native-panel : Canonical.Glue.OnArc (Canonical.SquareAt {A = A})
    Canonical.north Canonical.south (invEq e k)
  native-panel .fst = M.At.native
  native-panel .snd .fst = sym (image S.north) ∙ source .snd .fst
  native-panel .snd .snd = sym (image S.south) ∙ source .snd .snd

  complete-image : source ≡ native-panel
  complete-image = R.Sections.fixed-path
    (λ i → Canonical.SquareAt (M.ch i)) S.north S.south Canonical.north Canonical.south
    source native-panel image
    (compPathl-cancel (image S.north) (source .snd .fst))
    (compPathl-cancel (image S.south) (source .snd .snd))

  canonical-image : native-panel
    ≡ Canonical.Send.send-panel (invEq e k) (Canonical.disk-contr .fst)
  canonical-image = sym complete-image ∙ I.canonical-image
