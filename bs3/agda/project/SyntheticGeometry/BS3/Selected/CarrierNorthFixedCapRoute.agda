{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierNorthFixedCapRoute where

-- The actual common-circle cap route, expressed with the exact fixed
-- four-edge composition witnesses.  The original two marking corrections
-- are retained componentwise, after discharging the Sigma-boundary cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierNorthCapRoute as Cap
import SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps as Fixed
import SyntheticGeometry.BS3.Selected.SquareEdges as E

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Cap.Reading input A B e k using (start; finish; route; module C)
  module C = R.C using (core-step; plane-step; module M; module Src; module N; module NP)
  module M = C.M using (send)
  module Src = C.Src using (circle-image)
  module N = C.N using (north-adjust; module P)
  module P = N.P using (image)
  module NP = C.NP using (read-north)
  module F = Fixed.Reading input A B e k
    using (north-core; north-plane; core-gauge; plane-gauge; module NorthCore; module NorthPlane)
  module Core = F.NorthCore using (sequential; raw)
  module Plane = F.NorthPlane using (sequential; raw)

  core : C.core-step i0 ≡ C.core-step i1
  core = Core.sequential ∙ (λ i → E.change
    (F.core-gauge true i) (F.core-gauge false i)
    (F.core-gauge true i) (F.core-gauge false i) Core.raw)
  plane : C.plane-step i0 ≡ C.plane-step i1
  plane = Plane.sequential ∙ (λ i → E.change
    (F.plane-gauge true i) (F.plane-gauge false i)
    (F.plane-gauge true i) (F.plane-gauge false i) Plane.raw)

  route : R.start ≡ R.finish
  route = sym (cong M.send Src.circle-image) ∙ core ∙ sym plane
    ∙ cong NP.read-north (P.image true) ∙ N.north-adjust

  comparison : R.route ≡ route
  comparison = cong₂
    (λ p q → sym (cong M.send Src.circle-image) ∙ p ∙ sym q
      ∙ cong NP.read-north (P.image true) ∙ N.north-adjust)
    F.north-core F.north-plane
