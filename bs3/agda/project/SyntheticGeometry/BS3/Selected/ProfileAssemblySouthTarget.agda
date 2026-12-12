{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.ProfileAssemblySouthTarget where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (not)
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierSouthCoreAdjustedData as Core
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneAdjustedData as Plane
import SyntheticGeometry.BS3.Selected.CarrierSouthPlaneLaw as Law
import SyntheticGeometry.BS3.Selected.ProfileAssemblyImage as Image
import SyntheticGeometry.BS3.Selected.ProfileAssemblySouthCoordinates as Coord

module At (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) (k : B) where
  module C = Core.Reading input A B e k using (before; common; reading)
  module P = Plane.Reading input A B e k using (before; common; reading)
  module CI = Core.Reading.I input A B e k using (source)
  module PI = Plane.Reading.I input A B e k using (source)
  module CD = Core.Reading.D input A B e k using (circle-raw)
  module PD = Plane.Reading.D input A B e k using (circle-raw)
  module CF = Core.Reading.F input A B e k using (module ImageData)
  module CB = Core.Reading.Base input A B e k using (target)
  module PR = Plane.Reading.R input A B e k using (target)
  module Coordinates = Coord.At input A B e k using (d; c; Face; module Parts; module X; module Y; based)
  open Coordinates public using (d; c; Face; module Parts; module X; module Y)

  module CS = Image.Source
    (Core.Reading.M.f input A B e k ∘ Core.Reading.Source.core input A B e k)
    CI.source C.common CD.circle-raw
  module PS = Image.Source
    (Plane.Reading.L.read2 input A B e k ∘ Plane.Reading.Plane.plane input A B e k)
    PI.source P.common PD.circle-raw
  module CT = CS.Ending C.before (CB.target d) C.reading (CF.ImageData.cell d)
  module PT = PS.Ending P.before PR.target P.reading (Law.cell input A B e)

  private
    module L = Core.Reading input A B e k using (module Source; module I; module M; module Base;
      module R; module D; module F; common; gauge)
    module V = Plane.Reading input A B e k using (module Plane; module I; module L; module R;
      module D; common; gauge)
    -- Use the same two diagrams that define X.image and Y.image.
    module XJ = Image.Route L.Source.core L.M.f
      {x = L.I.source i0} {x′ = L.I.source i1}
      {y = L.I.target i0} {y′ = L.I.target i1}
      {z = L.Base.target d i0} {z′ = L.Base.target d i1}
      L.I.source L.I.target (L.Base.target d) L.I.before L.I.after refl L.R.after
      L.I.face (L.R.face d c) L.D.circle-raw L.D.carrier-raw L.F.raw
      L.D.first-reading (transportRefl L.F.raw) L.common L.gauge (L.F.ImageData.cell d)
      using (factor)
    module YJ = Image.Route V.Plane.plane V.L.read2
      {x = V.I.source i0} {x′ = V.I.source i1}
      {y = V.I.target i0} {y′ = V.I.target i1}
      {z = V.R.target i0} {z′ = V.R.target i1}
      V.I.source V.I.target V.R.target V.I.before V.I.after refl V.D.after
      V.I.face (refl ∙ lUnit V.R.target) V.D.circle-raw V.D.plane-raw V.R.raw
      V.D.first-reading (transportRefl V.R.raw) V.common V.gauge (Law.cell input A B e)
      using (factor)

    module H = Coord.At.H input A B e k using (core; plane; comparison)
    module R = Image.Read (L.M.f ∘ L.Source.core) L.I.source L.common L.D.circle-raw

  images : Face → X.image ≡ Y.image
  images h = R.compare {left = X.image} {right = Y.image}
    {d = H.core} {e = H.plane} H.comparison X.face Y.face h XJ.factor YJ.factor
