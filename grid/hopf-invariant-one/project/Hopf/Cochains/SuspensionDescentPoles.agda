{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.SuspensionDescentPoles where

-- The two observations of the actual descent chart recover the two
-- suspension poles.  These laws retain the selected coefficient inverses
-- and are useful when an axis or unit is a specified boundary observer.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Susp.Base
open import Hopf.Cochains.SectionPullback
open import Hopf.Cochains.SuspensionDescent

private
  variable
    ℓZ ℓP ℓA ℓL ℓR ℓB : Level

module Poles
  {Z : Type ℓZ} {P : Type ℓP} {A : Type ℓA}
  {L : Type ℓL} {R : Type ℓR} {B : Type ℓB}
  (al : A → L) (ar : A → R) (lb : L → B) (rb : R → B)
  (h : (a : A) → lb (al a) ≡ rb (ar a))
  (pb : IsPullback {lb = lb} {rb = rb} al ar h)
  (reference : P → A)
  (leftGood : isEquiv (λ p → al (reference p)))
  (rightGood : isEquiv (λ p → ar (reference p)))
  (overlapModel : (Z → P) ≃ B)
  (overlapConstant : (p : P) → equivFun overlapModel (constantFunction p)
    ≡ lb (al (reference p))) where

  module D = Descent al ar lb rb h pb reference leftGood rightGood
    overlapModel overlapConstant

  leftCoefficient : P ≃ L
  leftCoefficient = (λ p → al (reference p)) , leftGood

  rightCoefficient : P ≃ R
  rightCoefficient = (λ p → ar (reference p)) , rightGood

  leftObservation : (f : Susp Z → P)
    → al (equivFun D.suspensionModel f) ≡ al (reference (f north))
  leftObservation f = cong fst
    (secEq D.pullbackChart (equivFun D.compareEnds (Iso.fun suspensionDataIso f)))

  rightObservation : (f : Susp Z → P)
    → ar (equivFun D.suspensionModel f) ≡ ar (reference (f south))
  rightObservation f = cong (λ c → fst (snd c))
    (secEq D.pullbackChart (equivFun D.compareEnds (Iso.fun suspensionDataIso f)))

  decodedNorth : (f : Susp Z → P)
    → invEq leftCoefficient (al (equivFun D.suspensionModel f)) ≡ f north
  decodedNorth f = cong (invEq leftCoefficient) (leftObservation f)
    ∙ retEq leftCoefficient (f north)

  decodedSouth : (f : Susp Z → P)
    → invEq rightCoefficient (ar (equivFun D.suspensionModel f)) ≡ f south
  decodedSouth f = cong (invEq rightCoefficient) (rightObservation f)
    ∙ retEq rightCoefficient (f south)
