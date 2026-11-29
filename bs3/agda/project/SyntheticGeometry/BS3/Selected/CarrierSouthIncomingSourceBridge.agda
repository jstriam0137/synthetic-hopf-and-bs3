{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthIncomingSourceBridge where

-- Source face normalization is performed inside the actual contractible
-- carrier. The target bridge, chosen reflection, and all units remain.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthIncomingBridge as Original
import SyntheticGeometry.BS3.Selected.CarrierSouthIncomingEquatorBridge as Equator
import SyntheticGeometry.BS3.Selected.CarrierSourceReflectionFaces as SourceFaces
import SyntheticGeometry.BS3.Selected.CarrierNorthSourceFaces as OutSource
import SyntheticGeometry.BS3.Selected.CarrierReflectedSouthCanonical as Canonical
import SyntheticGeometry.BS3.Selected.ScalarReaderBridge as Scalar
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module Old = Original.Reading input B e k using (out-source; source)
  module E = Equator.Reading input B e k using (last₁; target; normalized; comparison)
  module Source = Original.Reading.Source input B e k using (core; incoming; leg-mark)
  module C = Original.Reading.C input B e k using (reflected-mark)
  module P = Original.Reading.P input B e k using (reflected-mark)
  module M = Original.Reading.M input B e k using (f)
  module R = Canonical.Reading input B e k using (normalized)
  module Faces = SourceFaces.Reading.South input B k using (incoming; exact)

  first = Source.leg-mark true
  u = cong (cong Source.core) (C.reflected-mark false)
  v = P.reflected-mark S.south
  before = Source.incoming
  SourceOut = refl ∙ first ≡ first ∙ refl
  SourceIn = u ∙ first ≡ before ∙ v
  form : SourceOut → SourceIn
    → cong (cong M.f) u ∙ ((cong (cong M.f) first ∙ refl) ∙ E.last₁)
      ≡ (cong (cong M.f) before ∙ refl) ∙ E.target
  form source-out source-in = Scalar.Reading.bridge (cong M.f)
    u v before first E.last₁ E.last₁ E.target source-out source-in
    (sym (lUnit E.last₁)) R.normalized

  outgoing : SourceOut
  outgoing = sym (lUnit first) ∙ rUnit first
  outgoing-beta : Old.out-source ≡ outgoing
  outgoing-beta = OutSource.Source.outgoing-exact input
  original : E.normalized ≡ form Old.out-source Old.source
  original = refl
  normalized = form outgoing Faces.incoming
  comparison : E.normalized ≡ normalized
  comparison = original ∙ cong₂ form outgoing-beta Faces.exact

