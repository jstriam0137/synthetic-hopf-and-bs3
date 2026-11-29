{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.Frames where

-- The actual octahedral frame family, using the constructed signed
-- cone antipode and the already proved local flag-sphere equivalences.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected using (isConnected)
import SyntheticGeometry.BS3.AxisFrames as Intrinsic
import SyntheticGeometry.BS3.OrbitDelooping as Orbit
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as Rotation
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Antipode
import SyntheticGeometry.BS3.Octahedral.Orbits as Orbits

module Geometry = Intrinsic.Family Rotation.FlagFamily
  (λ U → Antipode.reflection U .fst) Rotation.flags-locally-spheres Rotation.base-groupoid

open Geometry public using
  (FramesAt; Frames; sphere-connected; frames-at-connected; frame-inclusion;
   inclusion-set-fibres; frame-cover-comparison; frame-cover-sphere)

frames-connected : isConnected 2 Frames
frames-connected = Geometry.frames-connected Rotation.base-connected

module Marks = Orbits.Marks FramesAt

module Delooping = Orbit.MarkedPlane
  (λ (w : Frames) → Rotation.Axes (w .fst))
  (λ (w : Frames) → Orbits.Diagonals (w .fst))
  (λ w → Orbits.axes-set (w .fst)) (λ w → Orbits.diagonals-set (w .fst))
