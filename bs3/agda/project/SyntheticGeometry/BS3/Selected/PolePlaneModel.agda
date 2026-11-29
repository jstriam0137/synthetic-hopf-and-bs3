{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=64 #-}
module SyntheticGeometry.BS3.Selected.PolePlaneModel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Bool using (Bool; true; false; not)
import Cubical.HITs.Join as J
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierCircleRawComposition as Frame
import SyntheticGeometry.BS3.Selected.CarrierSourceReflectionFaces as Faces
import SyntheticGeometry.BS3.Selected.PairReflectionCoherence as Turn
import SyntheticGeometry.BS3.Selected.IncomingTargetPair as Raw
import SyntheticGeometry.BS3.Selected.CarrierPlaneIncomingBridge as Plane
import SyntheticGeometry.BS3.Selected.ScalarPastingGaugeTail as Tail
import SyntheticGeometry.BS3.Selected.PackedReaderWords as Packed
import SyntheticGeometry.BS3.Selected.PackedPlanePasting as Pasting
import SyntheticGeometry.BS3.Selected.IncomingTargetDiagram as Generic
open import SyntheticGeometry.BS3.Selected.Circle using (Real)

module Reading (input : Signed.Info not) (B : Type₀) (e : Real ≃ B) (k : B) (b : Bool) where
  module PB = Plane.Reading input Real B e k b using (bridge; raw; module L; module C; module R; module Bridge; module Out)
  module F = Frame.Motion input B k b using (module E; module P; module D)
  module R = Raw.Reading input B k using (module At; module Native)
  module P = R.At.P b using (a; b; c; d; bg; cg; dg; outgoing; incoming; pasted)
  module N = R.Native Real e b using (first; before; compare; native; form; head; Source; g; mark; turn; target; module P)
  module V = Faces.Reading input B k using (circle)

  p = J.push true (not b)
  q = J.push false (not b)
  f : F.D.core (J.inl true) ≡ F.D.core (J.inl false)
    → F.E.chart (F.D.core (J.inl true)) ≡ F.E.chart (F.D.core (J.inl false))
  f = cong F.E.chart
  g : F.P.plane (J.inl true) ≡ F.P.plane (J.inl false)
    → PB.L.read2 (F.P.plane (J.inl true)) ≡ PB.L.read2 (F.P.plane (J.inl false))
  g = cong PB.L.read2
  u = cong (cong F.D.core) (PB.C.reflected-mark b)
  m = cong (cong (cong F.D.core)) (V.circle b)
  h = Turn.natural F.D.core p q
  j = Turn.natural F.E.chart (cong F.D.core p) (cong F.D.core q)
  edge = PB.R.edge (not b)

  module At (s : P.d i0 ≡ P.d i1) (reading : s ≡ P.d)
    (at-end : edge i0 ≡ edge i1) (change : edge ≡ at-end) where
    module D = Generic.Diagram f g
      {x₀ = u i0} {x₁ = u i1} {x₂ = P.d i1} {x₃ = P.d i0}
      {y₀ = P.dg i0} {y₁ = P.dg i1} {z = edge i1}
      u P.a m P.b P.c P.d s reading h P.bg P.cg P.dg j N.first N.before
      P.outgoing P.incoming edge at-end change
      using (plane; raw; plane-source; module PlaneOut; module PlaneIn; whisker)
    private
      original-tail : (s : N.Source) → _
      original-tail s = Tail.Diagram.tail N.g N.mark N.turn N.before N.first
        (N.P.R.edge (not b)) N.target s N.P.I.reader
      first-piece = sym (cong PB.Bridge.whisker PB.Out.tail)
      second-piece = PB.Bridge.phi PB.raw
      module TargetPaste = Pasting.Diagram f g
        {x₀ = u i0} {x₁ = u i1} {x₂ = P.d i1} {x₃ = P.d i0}
        {y₀ = P.dg i0} {y₁ = P.dg i1} {z = edge i1}
        u P.a m P.b P.c P.d s
        reading h P.bg P.cg P.dg j N.first N.before
        P.outgoing P.incoming edge at-end change
        using (align; head; module W; module D)
      module NaturalPaste = Pasting.Natural F.D.core F.E.chart p q using (align; module P; module W)
      head-plane : N.head ≡ TargetPaste.head
      head-plane = refl
      pack-plane : NaturalPaste.W.packed ≡ TargetPaste.W.packed
      pack-plane = refl
      paste : P.pasted ≡ TargetPaste.D.paste-square
      paste = NaturalPaste.align ∙ pack-plane ∙ TargetPaste.align
      source-plane : N.head ∙ P.pasted ≡ D.plane-source
      source-plane i = head-plane i ∙ paste i
      first-plane : first-piece ≡ sym (cong D.whisker D.PlaneOut.tail)
      first-plane = refl
      second-plane : second-piece ≡ cong D.whisker (sym (lUnit D.raw))
      second-plane = refl
      tail-plane : original-tail D.plane-source ≡ D.PlaneIn.tail
      tail-plane = refl
  
      package : N.native ≡ Packed.pack3 first-piece second-piece (original-tail (N.head ∙ P.pasted))
      package = sym (Packed.expand3 first-piece second-piece (original-tail (N.head ∙ P.pasted)))
      transfer : Packed.pack3 first-piece second-piece (original-tail (N.head ∙ P.pasted))
        ≡ Packed.pack3 (sym (cong D.whisker D.PlaneOut.tail)) (cong D.whisker (sym (lUnit D.raw))) D.PlaneIn.tail
      transfer i = Packed.pack3 (first-plane i) (second-plane i) ((cong original-tail source-plane ∙ tail-plane) i)
  
    plane : PB.bridge ≡ D.plane
    plane = N.compare ∙ package ∙ transfer ∙ Packed.expand3
      (sym (cong D.whisker D.PlaneOut.tail)) (cong D.whisker (sym (lUnit D.raw))) D.PlaneIn.tail
