{-# OPTIONS --safe --cubical #-}
module Hopf.Tests.Spheres.HopfSpheresClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Hopf.Spheres.Index using (real; complex; quaternionic; octonionic)
import Hopf.Tests.Spheres.RealClient
import Hopf.Tests.Spheres.ComplexClient
import Hopf.Tests.Spheres.QuaternionicClient
import Hopf.Tests.Spheres.OctonionicClient
import Hopf.Spheres.HopfSpheres as F
import Hopf.Spheres.MeridianCoordinates as Coordinates

module Real where
  module A = F.At real
  module M = Coordinates.At real (F.unit real) (F.divideLeft real) (F.divideRight real)
  space : HSpace (S₊ 0 , F.unit real)
  space = A.hspace
  product : S₊ 0 → S₊ 0 → S₊ 0
  product = A.multiply
  leftUnit : (x : S₊ 0) → product (F.unit real) x ≡ x
  leftUnit = A.leftUnit
  rightUnit : (x : S₊ 0) → product x (F.unit real) ≡ x
  rightUnit = A.rightUnit
  coherent : leftUnit (F.unit real) ≡ rightUnit (F.unit real)
  coherent = A.coherent
  projection : S₊ 1 → S₊ 1
  projection = A.projection
  family : S₊ 1 → Type₀
  family = A.family
  total : Σ (S₊ 1) family ≃ S₊ 1
  total = A.totalEquiv
  projectionTotal : (z : Σ (S₊ 1) family) → projection (equivFun total z) ≡ fst z
  projectionTotal = A.projectionTotal
  fibre : (z : S₊ 1) → fiber projection z ≃ family z
  fibre = A.fiberChart
  fibres : (z : S₊ 1) → ∥ fiber projection z ≃ S₊ 0 ∥₁
  fibres = A.fibersMerely
  pole = equivFun A.Endpoint.F.baseEquiv
  northFibre : fiber projection (pole north) ≃ S₊ 0
  northFibre = compEquiv (fibre (pole north)) A.northChart
  southFibre : fiber projection (pole south) ≃ S₊ 0
  southFibre = compEquiv (fibre (pole south)) A.southChart
  clutch : (x y : S₊ 0) → subst family (cong pole (merid x)) (A.enterNorth y) ≡ A.enterSouth (product y x)
  clutch = A.meridianTransport
  northRead : (y : S₊ 0) → equivFun A.northChart (A.enterNorth y) ≡ y
  northRead = M.northRead
  readClutch : (x y : S₊ 0) → equivFun A.southChart (subst family (cong pole (merid x)) (A.enterNorth y)) ≡ product y x
  readClutch = M.clutching

module Complex where
  module A = F.At complex
  module M = Coordinates.At complex (F.unit complex) (F.divideLeft complex) (F.divideRight complex)
  space : HSpace (S₊ 1 , F.unit complex)
  space = A.hspace
  product : S₊ 1 → S₊ 1 → S₊ 1
  product = A.multiply
  leftUnit : (x : S₊ 1) → product (F.unit complex) x ≡ x
  leftUnit = A.leftUnit
  rightUnit : (x : S₊ 1) → product x (F.unit complex) ≡ x
  rightUnit = A.rightUnit
  coherent : leftUnit (F.unit complex) ≡ rightUnit (F.unit complex)
  coherent = A.coherent
  projection : S₊ 3 → S₊ 2
  projection = A.projection
  family : S₊ 2 → Type₀
  family = A.family
  total : Σ (S₊ 2) family ≃ S₊ 3
  total = A.totalEquiv
  projectionTotal : (z : Σ (S₊ 2) family) → projection (equivFun total z) ≡ fst z
  projectionTotal = A.projectionTotal
  fibre : (z : S₊ 2) → fiber projection z ≃ family z
  fibre = A.fiberChart
  fibres : (z : S₊ 2) → ∥ fiber projection z ≃ S₊ 1 ∥₁
  fibres = A.fibersMerely
  pole = equivFun A.Endpoint.F.baseEquiv
  northFibre : fiber projection (pole north) ≃ S₊ 1
  northFibre = compEquiv (fibre (pole north)) A.northChart
  southFibre : fiber projection (pole south) ≃ S₊ 1
  southFibre = compEquiv (fibre (pole south)) A.southChart
  clutch : (x y : S₊ 1) → subst family (cong pole (merid x)) (A.enterNorth y) ≡ A.enterSouth (product y x)
  clutch = A.meridianTransport
  northRead : (y : S₊ 1) → equivFun A.northChart (A.enterNorth y) ≡ y
  northRead = M.northRead
  readClutch : (x y : S₊ 1) → equivFun A.southChart (subst family (cong pole (merid x)) (A.enterNorth y)) ≡ product y x
  readClutch = M.clutching

module Quaternionic where
  module A = F.At quaternionic
  module M = Coordinates.At quaternionic (F.unit quaternionic) (F.divideLeft quaternionic) (F.divideRight quaternionic)
  space : HSpace (S₊ 3 , F.unit quaternionic)
  space = A.hspace
  product : S₊ 3 → S₊ 3 → S₊ 3
  product = A.multiply
  leftUnit : (x : S₊ 3) → product (F.unit quaternionic) x ≡ x
  leftUnit = A.leftUnit
  rightUnit : (x : S₊ 3) → product x (F.unit quaternionic) ≡ x
  rightUnit = A.rightUnit
  coherent : leftUnit (F.unit quaternionic) ≡ rightUnit (F.unit quaternionic)
  coherent = A.coherent
  projection : S₊ 7 → S₊ 4
  projection = A.projection
  family : S₊ 4 → Type₀
  family = A.family
  total : Σ (S₊ 4) family ≃ S₊ 7
  total = A.totalEquiv
  projectionTotal : (z : Σ (S₊ 4) family) → projection (equivFun total z) ≡ fst z
  projectionTotal = A.projectionTotal
  fibre : (z : S₊ 4) → fiber projection z ≃ family z
  fibre = A.fiberChart
  fibres : (z : S₊ 4) → ∥ fiber projection z ≃ S₊ 3 ∥₁
  fibres = A.fibersMerely
  pole = equivFun A.Endpoint.F.baseEquiv
  northFibre : fiber projection (pole north) ≃ S₊ 3
  northFibre = compEquiv (fibre (pole north)) A.northChart
  southFibre : fiber projection (pole south) ≃ S₊ 3
  southFibre = compEquiv (fibre (pole south)) A.southChart
  clutch : (x y : S₊ 3) → subst family (cong pole (merid x)) (A.enterNorth y) ≡ A.enterSouth (product y x)
  clutch = A.meridianTransport
  northRead : (y : S₊ 3) → equivFun A.northChart (A.enterNorth y) ≡ y
  northRead = M.northRead
  readClutch : (x y : S₊ 3) → equivFun A.southChart (subst family (cong pole (merid x)) (A.enterNorth y)) ≡ product y x
  readClutch = M.clutching

module Octonionic where
  module A = F.At octonionic
  module M = Coordinates.At octonionic (F.unit octonionic) (F.divideLeft octonionic) (F.divideRight octonionic)
  space : HSpace (S₊ 7 , F.unit octonionic)
  space = A.hspace
  product : S₊ 7 → S₊ 7 → S₊ 7
  product = A.multiply
  leftUnit : (x : S₊ 7) → product (F.unit octonionic) x ≡ x
  leftUnit = A.leftUnit
  rightUnit : (x : S₊ 7) → product x (F.unit octonionic) ≡ x
  rightUnit = A.rightUnit
  coherent : leftUnit (F.unit octonionic) ≡ rightUnit (F.unit octonionic)
  coherent = A.coherent
  projection : S₊ 15 → S₊ 8
  projection = A.projection
  family : S₊ 8 → Type₀
  family = A.family
  total : Σ (S₊ 8) family ≃ S₊ 15
  total = A.totalEquiv
  projectionTotal : (z : Σ (S₊ 8) family) → projection (equivFun total z) ≡ fst z
  projectionTotal = A.projectionTotal
  fibre : (z : S₊ 8) → fiber projection z ≃ family z
  fibre = A.fiberChart
  fibres : (z : S₊ 8) → ∥ fiber projection z ≃ S₊ 7 ∥₁
  fibres = A.fibersMerely
  pole = equivFun A.Endpoint.F.baseEquiv
  northFibre : fiber projection (pole north) ≃ S₊ 7
  northFibre = compEquiv (fibre (pole north)) A.northChart
  southFibre : fiber projection (pole south) ≃ S₊ 7
  southFibre = compEquiv (fibre (pole south)) A.southChart
  clutch : (x y : S₊ 7) → subst family (cong pole (merid x)) (A.enterNorth y) ≡ A.enterSouth (product y x)
  clutch = A.meridianTransport
  northRead : (y : S₊ 7) → equivFun A.northChart (A.enterNorth y) ≡ y
  northRead = M.northRead
  readClutch : (x y : S₊ 7) → equivFun A.southChart (subst family (cong pole (merid x)) (A.enterNorth y)) ≡ product y x
  readClutch = M.clutching
