{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthFixedCapRoute where

-- The actual common-circle cap route, expressed with the exact fixed
-- four-edge composition witnesses.  The original two marking corrections
-- are retained componentwise, after discharging the Sigma-boundary cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (true; false; not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCapRoute as Cap
import SyntheticGeometry.BS3.Selected.CarrierCircleFixedSteps as Fixed
import SyntheticGeometry.BS3.Selected.SquareEdges as E

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module R = Cap.Reading input A B e k using (start; finish; route; module C)
  module C = R.C using (core-step; plane-step; module M; module Src; module N; module NP)
  module M = C.M using (send)
  module Src = C.Src using (circle-to-section)
  module N = C.N using (south-adjust; module P)
  module P = N.P using (image)
  module NP = C.NP using (read-south)
  module F = Fixed.Reading input A B e k
    using (south-core; south-plane; core-gauge; plane-gauge; module SouthCore; module SouthPlane)
  module Core = F.SouthCore using (sequential; raw)
  module Plane = F.SouthPlane using (sequential; raw)

  core : C.core-step i0 ≡ C.core-step i1
  core = Core.sequential ∙ (λ i → E.change
    (F.core-gauge true i) (F.core-gauge false i)
    (F.core-gauge false i) (F.core-gauge true i) Core.raw)
  plane : C.plane-step i0 ≡ C.plane-step i1
  plane = Plane.sequential ∙ (λ i → E.change
    (F.plane-gauge true i) (F.plane-gauge false i)
    (F.plane-gauge false i) (F.plane-gauge true i) Plane.raw)

  route : R.start ≡ R.finish
  route = sym (cong M.send Src.circle-to-section) ∙ core ∙ sym plane
    ∙ cong NP.read-south (P.image false) ∙ N.south-adjust

  comparison : R.route ≡ route
  comparison = cong₂
    (λ p q → sym (cong M.send Src.circle-to-section) ∙ p ∙ sym q
      ∙ cong NP.read-south (P.image false) ∙ N.south-adjust)
    F.south-core F.south-plane
