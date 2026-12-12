{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MiddleCoordinates where

-- Read the intervening integral classes using the leading-letter
-- isomorphism, now transported to the loop space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; isSetℕ; module PlusBis)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (invGroupIso; compGroupIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import JamesThreeLetterProduct using (linear; quadratic; cubic)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.JamesPowers using (W; mul; third; fourth)
open import StemSeven.WordCoordinates
import StemSeven.WordDerivative as D
open PlusBis

D₂ = coHomFun 4 (fst encode) ST.∣ quadratic ∣₂
D₃ = coHomFun 6 (fst encode) ST.∣ cubic ∣₂

private
  pull : (n : ℕ) → GroupIso (coHomGr n W) (coHomGr n L)
  pull n = coHomIso n (equivToIso encode)

  shift : (n : ℕ) → GroupIso (coHomGr (2 +' n) L) (coHomGr n L)
  shift n = compGroupIso (invGroupIso (pull (2 +' n)))
    (compGroupIso (D.On.shift n) (pull n))

  from-word : (n : ℕ) (f : W → coHomK n) → coHom n L
  from-word n f = coHomFun n (fst encode) ST.∣ f ∣₂

  next : (n : ℕ) (f : W → coHomK (2 +' n)) (d : W → coHomK n) → D.On.Law n f d →
    Integral n (from-word n d) → Integral (2 +' n) (from-word (2 +' n) f)
  next n f d law (e , p) = compGroupIso (shift n) e ,
    (cong (Iso.fun (fst e)) (cong (Iso.fun (fst (pull n)))
      (cong (Iso.fun (fst (D.On.shift n))) (Iso.ret (fst (pull (2 +' n))) ST.∣ f ∣₂)
        ∙ D.On.compute n f d law)) ∙ p)

  lower-zero : (n : ℕ) → ((x : coHom (2 +' n) L) → x ≡ 0ₕ (2 +' n)) →
    (x : coHom n L) → x ≡ 0ₕ n
  lower-zero n zero x = sym (Iso.sec (fst (shift n)) x)
    ∙ cong (Iso.fun (fst (shift n))) (zero _) ∙ IsGroupHom.pres1 (snd (shift n))

abstract
  seventh : (x : coHom 7 L) → x ≡ 0ₕ 7
  seventh = lower-zero 7 ninth

  fifth : (x : coHom 5 L) → x ≡ 0ₕ 5
  fifth = lower-zero 5 seventh

  degree-four : Integral 4 D₂
  degree-four = next 2 quadratic linear (λ _ _ → refl) bottom

  degree-six : Integral 6 D₃
  degree-six = next 4 cubic quadratic (λ _ _ → refl) degree-four

  three : D₂ ⌣ D₁ ≡ mul 3 D₃
  three = gradedComm-⌣ 4 2 D₂ D₁
    ∙ cong (λ p → subst (λ n → coHom n L) p (D₁ ⌣ D₂))
      (isSetℕ _ _ (+'-comm 2 4) refl)
    ∙ transportRefl _ ∙ third (fst encode)

  four : D₃ ⌣ D₁ ≡ mul 4 D₄
  four = gradedComm-⌣ 6 2 D₃ D₁
    ∙ cong (λ p → subst (λ n → coHom n L) p (D₁ ⌣ D₃))
      (isSetℕ _ _ (+'-comm 2 6) refl)
    ∙ transportRefl _ ∙ fourth (fst encode)
