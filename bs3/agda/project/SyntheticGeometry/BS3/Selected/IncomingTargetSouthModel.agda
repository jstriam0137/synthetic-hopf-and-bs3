{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.IncomingTargetSouthModel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Frame
import SyntheticGeometry.BS3.Selected.CarrierSourceReflectionFaces as Faces
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Turn
import SyntheticGeometry.BS3.Selected.IncomingTargetDiagram as Generic
import SyntheticGeometry.BS3.Selected.IncomingTargetPair as Raw
import SyntheticGeometry.BS3.Selected.CarrierPlaneIncomingBridge as Plane
import SyntheticGeometry.BS3.Selected.CarrierSouthIncomingSourceBridge as Source
import SyntheticGeometry.BS3.Selected.CarrierReflectedSouthMappedFace as Reflected
import SyntheticGeometry.BS3.Selected.IncomingTargetMappedReader as MappedReader
import SyntheticGeometry.BS3.Selected.CarrierSouthScalarTargetWord as IncWord
import SyntheticGeometry.BS3.Selected.CarrierNorthScalarTargetWord as OutWord
import SyntheticGeometry.BS3.Selected.PackedIncomingBridge as Sealed
import SyntheticGeometry.BS3.Selected.PolePlaneModel as Pole
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) where
  module PB = Plane.Reading input Real B e k false using (bridge; module L)
  module S = Source.Reading input B e k using
    (u; first; before; v; normalized; outgoing; module E; module Faces; module M)
  module F = Frame.Motion input B k false using (module E; module P; module D)
  module R = Raw.Reading input B k using (module At; module Native)
  module P = R.At.P false using (a; d; bg; cg; dg; outgoing; incoming)
  module N = R.Native Real e false using (first; before; compare)
  module I = IncWord.Reading.At input Real B e k T.incoming using (v; w; change; module W)
  module O = OutWord.Reading.At input Real B e k T.outgoing using (module W)
  module V = Faces.Reading input B k using (circle; module South)
  module M = Reflected.Reading input B e k using (normalized; comparison; module Q)

  p = J.push true true
  q = J.push false true
  f : F.D.core (J.inl true) ≡ F.D.core (J.inl false)
    → F.E.chart (F.D.core (J.inl true)) ≡ F.E.chart (F.D.core (J.inl false))
  f = cong F.E.chart
  g : F.P.plane (J.inl true) ≡ F.P.plane (J.inl false)
    → PB.L.read2 (F.P.plane (J.inl true)) ≡ PB.L.read2 (F.P.plane (J.inl false))
  g = cong PB.L.read2
  m = cong (cong (cong F.D.core)) (V.circle false)
  h = Turn.natural F.D.core p q
  j = Turn.natural F.E.chart (cong F.D.core p) (cong F.D.core q)

  module D = Generic.Diagram f g
    {x₀ = S.u i0} {x₁ = S.u i1} {x₂ = P.d i1} {x₃ = P.d i0}
    {y₀ = P.dg i0} {y₁ = P.dg i1} {z = I.v i1}
    S.u P.a m S.first S.before P.d S.v
    V.South.source-reading h P.bg P.cg P.dg j N.first N.before
    P.outgoing P.incoming I.v I.w I.change
    using (core-source; prefix; frame; calibration; core; plane; whisker; Statement; module InH; module OutH)

  private
    module Start = Sealed.Reading (cong S.M.f) S.u S.v S.before S.first
      S.E.last₁ S.E.target S.outgoing using (transfer)
    module MC = MappedReader.Reading.At input B e k false S.v M.Q.source
    source-square : S.Faces.incoming ≡ D.core-source
    source-square = refl
    reader : M.normalized ≡ D.calibration
    reader = MC.compare

  core : S.normalized ≡ D.core
  core = Start.transfer source-square (M.comparison ∙ reader)
  plane : PB.bridge ≡ D.plane
  plane = Pole.Reading.At.plane input B e k false P.d refl
    (Pole.Reading.edge input B e k false) refl
