{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.FlagCircleGenerator where

-- Common-mark cyclicity is obtained from the actual total equator circle
-- and the literal normal vertex of the same finite sphere realization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (true)
open import Cubical.Homotopy.Connected
open import Cubical.HITs.S1 using (S¹)
import Cubical.HITs.Join as Join
open import SyntheticGeometry.BS3.ProjectivePlane using (two-point-origin)
open import SyntheticGeometry.BS3.Polar.Directions using (square-circle)
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.Octahedral.SignedFlagTorsor as Flags
import SyntheticGeometry.BS3.Octahedral.FlagNormalEndpoints as Normal
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.AxisFrames as Intrinsic
import SyntheticGeometry.BS3.LowerGeometry.CommonEquatorOrbit as Orbit
import SyntheticGeometry.BS3.LowerGeometry.DirectionAtPole as Direction
import SyntheticGeometry.BS3.LowerGeometry.PoleFrames as Pole
import SyntheticGeometry.BS3.LowerGeometry.CyclicCircle as Cyclic

Marks = Flags.FlagBase
Sphere : Marks → Type₀
Sphere m = C.FlagFamily (m .fst)
Directions : (m : Marks) → Sphere m → Type₀
Directions m = Intrinsic.Intrinsic.Direction (Anti.reflection (m .fst) .fst)
abstract
  pole : (m : Marks) → Sphere m
  pole m = Normal.Marked.normal-point (m .fst) (m .snd .fst) (m .snd .snd) true
  sphere-chart : (m : Marks) → Sphere m ≃ Join.join (two-point-origin .fst) (Orbit.Equator m)
  sphere-chart m = Normal.Marked.normal-sphere (m .fst) (m .snd .fst) (m .snd .snd)
  at-pole : (m : Marks) → sphere-chart m .fst (pole m) ≡ Join.inl true
  at-pole m = Normal.Marked.at-normal (m .fst) (m .snd .fst) (m .snd .snd) true
  at-opposite : (m : Marks) → sphere-chart m .fst (Anti.reflection (m .fst) .fst (pole m))
    ≡ Join.inl (Direction.flip two-point-origin true)
  at-opposite m = Normal.Marked.at-reflection (m .fst) (m .snd .fst) (m .snd .snd) true
    ∙ cong Join.inl (sym (Two.flip-bool (two-point-origin .snd) true))

module At (m : Marks) where
  private
    module Coordinate = Direction.FromChart (Sphere m) (Anti.reflection (m .fst) .fst)
      two-point-origin (Orbit.Equator m) (square-circle (Flags.labels m))
      (sphere-chart m) (pole m) true (at-pole m) (at-opposite m)
      using (equivalence)
  equator-direction : Orbit.Equator m ≃ Directions m (pole m)
  equator-direction = Coordinate.equivalence

Framed : Type₁
Framed = Σ[ m ∈ Marks ] F.FramesAt (m .fst)

private
  module Inclusion = Pole.Section Sphere pole Directions (λ m → F.sphere-connected (m .fst))
    using (include; include-connected)
  source-circle : S¹ ≃ (Σ[ m ∈ Marks ] Directions m (pole m))
  source-circle = compEquiv (invEquiv Orbit.total-circle) (Σ-cong-equiv-snd At.equator-direction)

map-from-circle : S¹ → Framed
map-from-circle = Inclusion.include ∘ source-circle .fst

map-connected : isConnectedFun 2 map-from-circle
map-connected = isConnectedComp Inclusion.include (source-circle .fst) 2
  Inclusion.include-connected (isEquiv→isConnected _ (source-circle .snd) 2)

module Generator = Cyclic.FromCircle map-from-circle map-connected using (at; hom; onto)

cyclic : (m : Framed) → Cyclic.Cyclic Framed m
cyclic = Generator.at
