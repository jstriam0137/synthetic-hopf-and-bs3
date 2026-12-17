{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthTest where

-- The suspension test for the marked unstable product is equivalent
-- to testing the α₁-composite on S⁶. Only one suspension remains.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Univalence using (hPropExt)
import Cubical.HITs.PropositionalTruncation
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.FromThree using (S)
open import StemSeven.PrimaryAssembly using (α₃)
open import StemSeven.SixKernel using (E)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.DoubleThree using (double; injective)
open import StemSeven.TorsionTransfer using (eight)
open import ThirdSphereLower using (module R)
open import ThirdEndpoints using (module Axis)
open import TenthSuspensions using (A)
open import QuaternionicImage using (E₃; E₄)
open import TenthDescent using (E₅)
open import HigherStems.HopfPrimary using (module Three; module Seven)
open import LowProducts using (module StableRight)
open import SuspendedClasses using (compose-class; up∙)
open import MarkedThirdProduct using (mark; three; nonzero; compose; evaluate)
open import BetaTriple using (post)
open import BetaOne as B using (α₁)
import LiteralRise
import StemSeven.JamesCoordinates as Coord
import StemSeven.ThirdWitness as W
import FifthInjection

x₄ : fst (A 4)
x₄ = fst E₃ mark
x₅ : fst (A 5)
x₅ = fst E₄ x₄

Survives = ¬ (x₅ ≡ 1π' 15)

private
  open IsGroupHom
  module C = Coord.On q chart 12
  module D = Axis 1
  module J = LiteralRise.From 5 (S₊∙ 3)
  module K = LiteralRise.From 12 (S₊∙ 3)
  w = fst (J.rise 3) W.element

  pre : fst (Seven.G 0) → GroupHom D.G (A 6)
  pre = ST.rec isSetGroupHom (λ g → StableRight.precompose 7 0 g (S₊∙ 6))

  abstract
    natural : (g : fst S) (a : fst W.G) →
      fst (K.rise 3) (fst (compose g) a) ≡ fst (pre (fst E g)) (fst (J.rise 3) a)
    natural = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ g a →
      cong (fst (K.rise 3)) (evaluate a ∣ g ∣₂ ∙ cong (fst (π'∘∙Hom 12 a)) (sym (R.compare 3 g)))
      ∙ sym (K.compare 3 (a ∘∙ R.literal 3 g))
      ∙ compose-class 3 a (R.literal 3 g)
      ∙ cong₂ (λ x y → fst (pre x) y) (R.compare 6 g) (J.compare 3 a)

    exact : D.Exact w
    exact = (sym (homPresℤ· (J.rise 3) W.element (pos 3))
      ∙ cong (fst (J.rise 3)) W.period ∙ pres1 (snd (J.rise 3))) ,
      λ p → W.nonzero (injective _ (sym (retEq (fst (Three.step 0)) _)
        ∙ cong (invEq (fst (Three.step 0))) (p ∙ sym (pres1 (snd (Three.step 0))))
        ∙ retEq (fst (Three.step 0)) _))

    exchange : (a b : fst D.G) → D.Exact a → D.Killed b →
      isInKer (pre (fst E α₃)) a → isInKer (pre (fst E α₃)) b
    exchange a b t u p = let n , e = D.multiple a b t u in
      cong (fst (pre (fst E α₃))) (sym e) ∙ homPresℤ· (pre (fst E α₃)) a (pos n)
        ∙ cong (pos n ℤ[ A 6 ]·_) p ∙ rUnitℤ· (A 6) (pos n)

    apply : (z : fst (Seven.G 0)) → fst (pre z) ∣ α₁ 1 ∣₂ ≡ fst post z
    apply = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

abstract
  first : ¬ (x₄ ≡ 1π' 14)
  first p = nonzero (C.injective mark (cong (fst C.∂) p ∙ pres1 (snd C.∂)))

  period₄ : pos 3 ℤ[ A 4 ]· x₄ ≡ 1π' 14
  period₄ = sym (homPresℤ· E₃ mark (pos 3)) ∙ cong (fst E₃) three ∙ pres1 (snd E₃)

  period₅ : pos 3 ℤ[ A 5 ]· x₅ ≡ 1π' 15
  period₅ = sym (homPresℤ· E₄ x₄ (pos 3)) ∙ cong (fst E₄) period₄ ∙ pres1 (snd E₄)

  criterion : (x₅ ≡ 1π' 15) ≡ isInKer post (fst E α₃)
  criterion = hPropExt (ST.squash₂ _ _) (ST.squash₂ _ _)
    (λ p → sym (apply _) ∙ exchange w _ exact (B.three 1)
      (sym (natural α₃ W.element) ∙ cong (fst E₅) p ∙ pres1 (snd E₅)))
    (λ p → FifthInjection.injective _ (natural α₃ W.element
      ∙ exchange _ w (B.three 1 , B.nonzero 1) (fst exact) (apply _ ∙ p)))

  bottom : isInIm E₄ (pos 8 ℤ[ A 5 ]· x₅)
  bottom = Cubical.HITs.PropositionalTruncation.∣ pos 8 ℤ[ A 4 ]· x₄ , homPresℤ· E₄ x₄ (pos 8) ∣₁

  survives-eight : Survives → ¬ (pos 8 ℤ[ A 5 ]· x₅ ≡ 1π' 15)
  survives-eight nz p = nz (sym (snd (eight 1) (A 5) x₅ period₅)
    ∙ cong (pos (fst (eight 1)) ℤ[ A 5 ]·_) p ∙ rUnitℤ· (A 5) (pos (fst (eight 1))))
