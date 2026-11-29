{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.CarrierSouthPlaneDiagram where

-- The fixed native south route is the exact complete circle-plane/read2
-- normalizer composition. The reader's original unit adjustment remains
-- in its final cell, and all raw readings retain their chosen witnesses.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Bool using (true; false; not)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.SignedCarrierMotion as Signed
import SyntheticGeometry.BS3.Selected.CarrierPoleNormalizerData as Pole
import SyntheticGeometry.BS3.Selected.CarrierNativeCaps as Native
import SyntheticGeometry.BS3.Selected.CarrierLongitude as Longitude
import SyntheticGeometry.BS3.Selected.SquareRebaseInterchange as T
import SyntheticGeometry.BS3.Selected.SquareRebaseCanonicalImage as Canonical
import SyntheticGeometry.BS3.Selected.SquareRebaseImageComposition as Compose

module Reading (input : Signed.Info not) (A B : Type₀) (e : A ≃ B) where
  module N = Native.Reading input A B e
    using (edge; south-adjust; native-south; module L; module P)
  module L = N.L using (read2)
  module P = N.P using (image; module P; module D)
  module Plane = P.P using (plane; shared)
  module D = P.D using (circle-column)
  module Binding = Pole.Native input B false using (exact; module Image)
  module I = Binding.Image using (source; target; before; after; face; calculation)

  circle-raw : T.Fill (I.source i0)
  circle-raw = Longitude.read (D.circle-column false) true false
  plane-raw : T.Fill (I.target i0)
  plane-raw = Longitude.read (Plane.shared false) true false
  first-reading : T.read Plane.plane I.before circle-raw ≡ plane-raw
  first-reading = fromPathP
    (Longitude.read-map Plane.plane (D.circle-column false) true false)

  target-fixed : T.Frame {X = S.Susp (S.Susp A)} S.north S.south
  target-fixed = T.quad (S.merid S.north) (S.merid S.south)
    (S.merid S.south) (S.merid S.north)
  after : T.map L.read2 (I.target i1) ≡ target-fixed
  after t T.top = N.edge true t
  after t T.bottom = N.edge false t
  after t T.outgoing = N.edge false t
  after t T.incoming = N.edge true t
  send : T.Fill (I.target i1) → T.Fill target-fixed
  send = T.read L.read2 after
  module Reader = Canonical.At L.read2 I.target after plane-raw
    using (target; raw; image; sequential; exact)

  module Diagram = Compose.Diagram Plane.plane L.read2
    {x = I.source i0} {x′ = I.source i1}
    {y = I.target i0} {y′ = I.target i1}
    {z = Reader.target i0} {z′ = target-fixed}
    I.source I.target Reader.target I.before I.after refl after
    I.face (refl ∙ lUnit Reader.target)
    circle-raw plane-raw Reader.raw first-reading (transportRefl Reader.raw)
    using (g₁; first-image; second-image; new; direct-image; composition)

