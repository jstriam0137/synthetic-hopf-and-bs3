{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.SteenrodSource.OnePowerFormula where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties hiding (decode)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.sum-temp2
open import HopfInvariantOne.SteenrodSource.Cubical.Cohomology.EilenbergMacLane.Steenrod.Base
open import HopfInvariantOne.SteenrodSource.CoefficientHorner
open import HopfInvariantOne.SteenrodSource.SquareCoefficients
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open import HopfInvariantOne.SteenrodSource.CoefficientLinear
open import HopfInvariantOne.SteenrodSource.PowerArithmetic
open import HopfInvariantOne.SteenrodSource.ZerothOne

open PlusBis

private
  first-zero : (e : EM ℤ/2 1) → coefficients 1 e .fst .fst ≡ 0ₖ {G = ℤ/2} 0
  first-zero = EM→Prop ℤ/2 0 (λ _ → AbGroupStr.is-set (ℤ/2 .snd) _ _)
    (cong (λ (v : EM ℤ/2 ˣ 2) → v .fst .fst) (coefficients-zero 1))

  middle-square : (e : EM ℤ/2 1) → Sq 1 0 (1 , refl) e ≡ coefficients 1 e .fst .snd
  middle-square e = coefficients-square 1 0 (1 , refl) e
    ∙ cong (λ p → projˣ (EM ℤ/2) 2 1 p (coefficients 1 e))
        (isProp≤ _ (1 , refl))
    ∙ transportRefl (coefficients 1 e .fst .snd)

abstract
  coefficients-one : (e : EM ℤ/2 1)
    → coefficients 1 e ≡ ((0ₖ {G = ℤ/2} 0 , e) , mul 1 1 e e)
  coefficients-one e = ΣPathP
    (ΣPathP (first-zero e , sym (middle-square e) ∙ Sq-zero-degree-one (1 , refl) e)
      , coefficients-top 1 e
        ∙ sym (mul-source 1 1 e e ∙ transportRefl (⌣ₖ₂ {n = 1} {m = 1} e e)))

  power-one : (e t : EM ℤ/2 1)
    → power 1 e t ≡ mul 1 1 t e +ₖ mul 1 1 e e
  power-one e t =
    sym (coefficients-power 1 e t)
    ∙ cong (λ v → decode 2 v t) (coefficients-one e)
    ∙ decode-step-mul 1 ((0ₖ {G = ℤ/2} 0 , e) , mul 1 1 e e) t
    ∙ cong (λ z → _+ₖ_ {G = ℤ/2} {n = 2} (mul 1 1 t z) (mul 1 1 e e))
        (decode-step-mul 0 (0ₖ {G = ℤ/2} 0 , e) t
          ∙ cong (λ z → _+ₖ_ {G = ℤ/2} {n = 1} z e)
              (cong (mul 1 0 t) (decode-zero (0ₖ {G = ℤ/2} 0) t)
                ∙ mul-zero-right 1 0 t)
          ∙ lUnitₖ 1 e)

  power-one-square-zero : (e : EM ℤ/2 1) → mul 1 1 e e ≡ 0ₖ 2
    → (t : EM ℤ/2 1) → power 1 e t ≡ mul 1 1 t e
  power-one-square-zero e square-zero t = power-one e t
    ∙ cong (mul 1 1 t e +ₖ_) square-zero
    ∙ rUnitₖ 2 (mul 1 1 t e)
