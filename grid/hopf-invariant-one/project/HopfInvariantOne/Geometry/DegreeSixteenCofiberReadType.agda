{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenCofiberReadType where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Bool using (true)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Aug
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Named
import HopfInvariantOne.Geometry.Degree17TopCoordinate as Top
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits

module I = Sphere.Initial 59 using (module S)
module Cof = Aug.At I.S.projection 74 using (Forms)
unit = invEq (Bits.binary .fst) true
Reading = Σ[ form ∈ Cof.Forms .fst ] form .fst .fst (Named.At.square 59 Top.top) ≡ unit
