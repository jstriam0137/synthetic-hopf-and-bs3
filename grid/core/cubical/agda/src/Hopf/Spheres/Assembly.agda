{-# OPTIONS --safe --cubical #-}
module Hopf.Spheres.Assembly where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Homotopy.HSpace using (HSpace)
open import Hopf.Spheres.Index
import Hopf.Cochains.UniformGridMultiplication as Grid
import Hopf.Homotopy.NormalizedHopf as Normalize
import Hopf.Spheres.Meridian as Clutch

raw : (a : AlgebraCase) → Sphere a → Sphere a → Sphere a
raw = Grid.Concrete.multiply

module At (a : AlgebraCase) (e : Sphere a)
  (left : (x : Sphere a) → isEquiv (raw a x))
  (right : (y : Sphere a) → isEquiv (λ x → raw a x y)) where
  module Endpoint = Normalize.Construction (sphere-dimension a) (Sphere a , e)
    (raw a) left right (idEquiv (Sphere a))
  module Meridian = Clutch.Construction (sphere-dimension a) (Sphere a , e)
    (raw a) left right (idEquiv (Sphere a))

  open Endpoint public using (hspace; multiply; normalizedMultiplicationFormula; normalizedLeft; normalizedRight;
    family; totalEquiv; projection; projectionTotal; fiberChart; fibersMerely; northChart; southChart)
  open Meridian public using (enterNorth; enterSouth; meridianTransport)
  leftUnit : (x : Sphere a) → multiply (e) x ≡ x
  leftUnit = HSpace.μₗ hspace
  rightUnit : (x : Sphere a) → multiply x (e) ≡ x
  rightUnit = HSpace.μᵣ hspace
  coherent : leftUnit (e) ≡ rightUnit (e)
  coherent = HSpace.μₗᵣ hspace
