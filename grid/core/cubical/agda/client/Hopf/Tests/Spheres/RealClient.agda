{-# OPTIONS --safe --cubical #-}
module Hopf.Tests.Spheres.RealClient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Hopf.Spheres.Real as R

sphereOperation : HSpace (S₊∙ 0)
sphereOperation = R.realHSpace

mapOfCircles : S₊ 1 → S₊ 1
mapOfCircles = R.realHopf

total : Σ (S₊ 1) R.family ≃ S₊ 1
total = R.totalEquiv

fibres : (b : S₊ 1) → ∥ fiber mapOfCircles b ≃ S₊ 0 ∥₁
fibres = R.fibersMerely

chart : (b : S₊ 1) → fiber mapOfCircles b ≃ R.family b
chart = R.fiberChart
