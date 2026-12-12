{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.Real where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; true)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Hopf.Spheres.Index using (real)
open import Hopf.Geometry.GridUnitPrincipalCarriers using (left)
import Hopf.Carriers.FiniteGridCarrier as Finite
import Hopf.Carriers.FiniteGridCarrierGeometry as Geometry
import Hopf.Cochains.UniformGridMultiplication as Factory
import Hopf.Homotopy.RealSign as Sign
import Hopf.Spheres.Real.SignCells as Cells
import Hopf.Spheres.Real.CarrierFaceEvaluation as Faces
import Hopf.Spheres.Real.ChartEvaluation as Charts
import Hopf.Homotopy.NormalizedHopf as Normalize

module Raw = Factory.Concrete real using (multiply; product; carriedReadback; identitySection)
module R where
  module C = Faces.Construction.C real (Finite.At.concrete real) Bool
    using (Certificate; mapCertificate)
  module Face = Faces.Construction.Face real (Finite.At.concrete real) Bool
    using (valid; intoAxis; module AtVertex)
module G = Geometry.Construction real (Finite.At.concrete real) using (T; carrierRegion; module W)
open Cells using (corner)

module Corner (x y : Bool) where
  z = Sign.real-multiply x y
  p = corner x y
  t = corner true z
  module Face = R.Face p (Cells.valid x y)
  member : G.T p t
  member = refl , Cells.outputMember x y
  cert : R.C.Certificate (G.T p) t
  cert q h = G.W.down (G.carrierRegion p) h member
  module V = Face.AtVertex refl t refl cert

  abstract
    readback : Raw.multiply x y ≡ z
    readback =
      sym (Charts.Pair.beta Bool x y Face.valid Raw.product)
      ∙ cong V.Input.evaluate15 Raw.carriedReadback
      ∙ V.readVertex Raw.identitySection
      ∙ Charts.Target.identityBeta z (R.C.mapCertificate Face.intoAxis cert)

rawSign : (x y : Bool) → Raw.multiply x y ≡ Sign.real-multiply x y
rawSign = Corner.readback

leftTranslations : (x : Bool) → isEquiv (Raw.multiply x)
leftTranslations x = subst isEquiv (sym (funExt (rawSign x))) (Sign.real-left-translations x)

rightTranslations : (y : Bool) → isEquiv (λ x → Raw.multiply x y)
rightTranslations y = subst isEquiv (sym (funExt (λ x → rawSign x y))) (Sign.real-right-translations y)

module Endpoint = Normalize.Construction 0 (S₊∙ 0) Raw.multiply leftTranslations rightTranslations (idEquiv Bool)
open Endpoint public using (multiply; family; totalEquiv; fiberChart; northChart; southChart; fibersMerely)

realHSpace : HSpace (S₊∙ 0)
realHSpace = Endpoint.hspace

realHopf : S₊ 1 → S₊ 1
realHopf = Endpoint.projection
