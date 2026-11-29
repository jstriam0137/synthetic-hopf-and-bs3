{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.CyclicMarkedFrames where

-- Literal reassociation puts both produced circle generators on the
-- marking covers used by the orbit diagram and its subgroup readers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.HITs.S1 using (S¹)
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.OrientedAxisLoops as Oriented
import SyntheticGeometry.BS3.LowerGeometry.AxialCircleGenerator as Axis
import SyntheticGeometry.BS3.LowerGeometry.FlagCircleGenerator as Flag
import SyntheticGeometry.BS3.LowerGeometry.CyclicCircle as Cyclic

axis-reorder : Iso Axis.Framed Oriented.Oriented
axis-reorder .Iso.fun ((U , v) , t) = (U , t) , v
axis-reorder .Iso.inv ((U , t) , v) = (U , v) , t
axis-reorder .Iso.sec _ = refl
axis-reorder .Iso.ret _ = refl

flag-reorder : Iso Flag.Framed F.Marks.Flags
flag-reorder .Iso.fun ((U , a , d) , t) = (U , t) , a , d
flag-reorder .Iso.inv ((U , t) , a , d) = (U , a , d) , t
flag-reorder .Iso.sec _ = refl
flag-reorder .Iso.ret _ = refl

abstract
  pole-circle : S¹ → Oriented.Oriented
  pole-circle = Iso.fun axis-reorder ∘ Axis.map-from-circle
  pole-connected : isConnectedFun 2 pole-circle
  pole-connected = isConnectedComp (Iso.fun axis-reorder) Axis.map-from-circle 2
    (isEquiv→isConnected _ (isoToEquiv axis-reorder .snd) 2) Axis.map-connected

  flag-circle : S¹ → F.Marks.Flags
  flag-circle = Iso.fun flag-reorder ∘ Flag.map-from-circle
  flag-connected : isConnectedFun 2 flag-circle
  flag-connected = isConnectedComp (Iso.fun flag-reorder) Flag.map-from-circle 2
    (isEquiv→isConnected _ (isoToEquiv flag-reorder .snd) 2) Flag.map-connected

module Pole = Cyclic.FromCircle pole-circle pole-connected using (at)
module Common = Cyclic.FromCircle flag-circle flag-connected using (at)

pole-cyclic : (s : Oriented.Oriented) → Cyclic.Cyclic Oriented.Oriented s
pole-cyclic = Pole.at
flag-cyclic : (s : F.Marks.Flags) → Cyclic.Cyclic F.Marks.Flags s
flag-cyclic = Common.at
