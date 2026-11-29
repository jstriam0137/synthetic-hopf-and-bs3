{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.AxialCircleGenerator where

-- The actual oriented-pole frame group is cyclic.  The generating circle
-- is the total of its own equator family, and the map is the connected
-- inclusion of directions at the literal signed pole.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl)
open import Cubical.Homotopy.Connected
open import Cubical.HITs.S1 using (S¹)
import Cubical.HITs.Join as Join
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as Anti
import SyntheticGeometry.BS3.Octahedral.AxisPolar as AP
import SyntheticGeometry.BS3.Octahedral.AxisAntipode as AA
import SyntheticGeometry.BS3.Octahedral.AxisCircle as Circle
import SyntheticGeometry.BS3.AxisFrames as Intrinsic
import SyntheticGeometry.BS3.LowerGeometry.OrientedSquareOrbit as Orbit
import SyntheticGeometry.BS3.LowerGeometry.DirectionAtPole as Direction
import SyntheticGeometry.BS3.LowerGeometry.PoleFrames as Pole
import SyntheticGeometry.BS3.LowerGeometry.CyclicCircle as Cyclic

open Orbit using (Marks; axial; sign)

Sphere : Marks → Type₀
Sphere m = C.FlagFamily (m .fst)
pole : (m : Marks) → Sphere m
pole m = P.realization-vertex (inl (axial m , sign m))
Directions : (m : Marks) → Sphere m → Type₀
Directions m = Intrinsic.Intrinsic.Direction (Anti.reflection (m .fst) .fst)

module At (m : Marks) where
  private
    U = m .fst
    i = axial m
    s = sign m
    chart = AP.coordinate-poles U i
    at-pole : chart .fst (pole m) ≡ Join.inl s
    at-pole = AP.coordinate-corner U i s
    at-opposite : chart .fst (Anti.reflection U .fst (pole m))
      ≡ Join.inl (Direction.flip (C.Signs U i , C.signs-locally U i) s)
    at-opposite = AA.coordinate-equivariant U i (pole m)
      ∙ cong (Join.join→ (Direction.flip (C.Signs U i , C.signs-locally U i))
        (AA.axis-equator-reflection U i .fst)) at-pole
    module Coordinate = Direction.FromChart (Sphere m) (Anti.reflection U .fst)
      (C.Signs U i , C.signs-locally U i) (AP.axis-equator U i) (Circle.axis-circles U i)
      chart (pole m) s at-pole at-opposite using (equivalence)
  equator-direction : AP.axis-equator U i ≃ Directions m (pole m)
  equator-direction = Coordinate.equivalence

Framed : Type₁
Framed = Σ[ m ∈ Marks ] F.FramesAt (m .fst)

private
  module Inclusion = Pole.Section Sphere pole Directions (λ m → F.sphere-connected (m .fst))
    using (include; include-connected)
  source-circle : S¹ ≃ (Σ[ m ∈ Marks ] Directions m (pole m))
  source-circle = compEquiv (invEquiv Orbit.actual-equator-total)
    (Σ-cong-equiv-snd At.equator-direction)

map-from-circle : S¹ → Framed
map-from-circle = Inclusion.include ∘ source-circle .fst

map-connected : isConnectedFun 2 map-from-circle
map-connected = isConnectedComp Inclusion.include (source-circle .fst) 2
  Inclusion.include-connected (isEquiv→isConnected _ (source-circle .snd) 2)

module Generator = Cyclic.FromCircle map-from-circle map-connected using (at; hom; onto)

cyclic : (m : Framed) → Cyclic.Cyclic Framed m
cyclic = Generator.at
