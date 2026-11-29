{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.QuaternionicImaginaries where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.S1.Base using (S¹)
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.SuspensionInversion as Reflection
import SyntheticGeometry.BS3.CayleyDickson as CD

private
  variable ℓB : Level

module Construction (B : Pointed ℓB) (e : S₊∙ 3 ≃∙ Ω B)
  (multiply : S₊ 3 → S₊ 3 → S₊ 3)
  (left-unit : (x : S₊ 3) → multiply S.north x ≡ x)
  (right-unit : (x : S₊ 3) → multiply x S.north ≡ x)
  (product : (x y : S₊ 3) → e .fst .fst (multiply x y) ≡ e .fst .fst x ∙ e .fst .fst y) where
  reflect : S₊ 2 → S₊ 2
  reflect = S.invSusp
  conjugate : S₊ 3 → S₊ 3
  conjugate = S.suspFun reflect
  negative : S₊ 3 → S₊ 3
  negative x = S.invSusp (conjugate x)

  conjugation : (x : S₊ 3) → e .fst .fst (conjugate x) ≡ sym (e .fst .fst x)
  conjugation x = cong (e .fst .fst) (Reflection.Stable.stable-flip S¹ x)
    ∙ Reflection.Based.suspension-inversion S.north (pt B) (e .fst .fst) (e .snd) x
  negation : (x : S₊ 3) → negative x ≡ x
  negation = Reflection.Stable.negative-identity S¹

  imaginaries : CD.Imaginaroid (S₊ 2)
  imaginaries .CD.Imaginaroid.reflect = reflect
  imaginaries .CD.Imaginaroid.reflect-involutive = S.invSusp²
  imaginaries .CD.Imaginaroid.multiply = multiply
  imaginaries .CD.Imaginaroid.unit-left = left-unit
  imaginaries .CD.Imaginaroid.unit-right = right-unit
  imaginaries .CD.Imaginaroid.factor-negative x y = cong (multiply x) (negation y)
    ∙ sym (negation (multiply x y))
  imaginaries .CD.Imaginaroid.conjugate-inverse x = isoFunInjective (equivToIso (e .fst)) _ _
    (product (conjugate x) x ∙ cong (_∙ e .fst .fst x) (conjugation x)
      ∙ lCancel (e .fst .fst x) ∙ sym (e .snd))
  imaginaries .CD.Imaginaroid.conjugate-product x y = isoFunInjective (equivToIso (e .fst)) _ _
    (conjugation (multiply x y) ∙ cong sym (product x y) ∙ symDistr (e .fst .fst x) (e .fst .fst y)
      ∙ cong₂ _∙_ (sym (conjugation y)) (sym (conjugation x)) ∙ sym (product (conjugate y) (conjugate x)))
