{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenOperationReadType where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Bool using (true)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as Aug
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Bits
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)

module A = Aug.On (Sphere.Initial.fundamental 59) 74 using (Forms)
term = SqRed⁺ 60 16 ST.∣ idfun∙ (EM∙ ℤ/2 60) ∣₂
unit = invEq (Bits.binary .fst) true
Reading = Σ[ form ∈ A.Forms .fst ] form .fst .fst term ≡ unit
