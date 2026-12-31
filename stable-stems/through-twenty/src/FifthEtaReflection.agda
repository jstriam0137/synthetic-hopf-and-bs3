{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthEtaReflection where

-- Precomposing a class in π₉(ΩS⁹) by Eη₈² detects it. The generator
-- goes to the unique involution in the third stable stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableSecond using (second-stem)
open import LowProducts using (η; η²; η·η²)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import SevenFibreHopf using (module Adj)
open import ElevenEtaLift using (natural)
open import TodaFibreReflection using (Reflects)
import StemSeven.EtaPre as Pre
open IsGroupHom

Y = Ω (S₊∙ 9)
a = η² 4

private
  module A = Adj (S₊∙ 8)
  module C = Chart 23 (π'Gr 11 (S₊∙ 9)) (third-stem 4)
  e = first 6
  pre = Pre.With.At.by (η² 5) (S₊∙ 9)

  abstract
    detects : (x : π' 10 (S₊∙ 9)) → fst pre x ≡ 1π' 12 → x ≡ 1π' 10
    detects x p = sym (secEq (fst e) x) ∙ ℤ/2-elim
      {A = λ i → fst pre (fst (fst e) i) ≡ 1π' 12 → fst (fst e) i ≡ 1π' 10}
      (λ _ → pres1 (snd e)) (λ q → Empty.rec (snotz (C.detect 12
        (cong (pos 12 ℤ[ π'Gr 11 (S₊∙ 9) ]·_) (third-stem-at-one 4)
          ∙ sym (η·η² 4) ∙ cong (fst pre) (sym (first-at-one 6)) ∙ q))))
      (invEq (fst e) x) (cong (fst pre) (secEq (fst e) x) ∙ p)

abstract
  reflects : Reflects a Y
  reflects k p = isoFunInjective (fst (A.adj 8)) ∣ k ∣₂ (1π' 9)
    (detects (fst (A.up 8) ∣ k ∣₂)
      (natural (S₊∙ 8) (η² 5) ∣ k ∣₂ ∙ cong (fst (A.up 10))
        (cong ∣_∣₂ (cong (k ∘∙_) (sym (Pre.With.to-normal a))) ∙ p)
        ∙ pres1 (snd (A.up 10))) ∙ sym (pres1 (snd (A.up 8))))

  binary : (k : S₊∙ 9 →∙ Y) → Period 2 (π'Gr 10 Y) ∣ k ∘∙ suspFun∙ (fst a) ∣₂
  binary k = send {n = 2} (π'∘∙Hom 10 k) ∣ suspFun∙ (fst a) ∣₂
    (Chart.period 1 (π'Gr 10 (S₊∙ 9)) (second-stem 5) ∣ suspFun∙ (fst a) ∣₂)
