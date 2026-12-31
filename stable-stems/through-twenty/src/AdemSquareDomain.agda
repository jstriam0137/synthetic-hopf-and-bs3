{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module AdemSquareDomain where

-- Universal space for the relation Sq⁴ Sq⁴ + Sq⁶ Sq² + Sq³ Sq⁴ Sq¹ = 0.
-- A point records the three nullhomotopies, including their orientations.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using
  (module PointedArrow; cofiber-extension∙; nullhomotopy-at-basepoint)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import SuspendedProjectiveClass using (K; square; after-one)
open import AdemReference using (U; Y₀; R)

second : U →∙ K 62
second = Sq⁺∙ 60 2

fourth : U →∙ K 64
fourth = Sq⁺∙ 60 4

fifth : U →∙ K 65
fifth = Sq⁺∙ 61 4 ∘∙ Sq⁺∙ 60 1

Data : typ U → Type
Data u = (fst second u ≡ pt (K 62)) × (fst fourth u ≡ pt (K 64)) × (fst fifth u ≡ pt (K 65))

A : Pointed₀
A = (Σ[ u ∈ typ U ] Data u) , (pt U , snd second , snd fourth , snd fifth)

p : A →∙ U
p = fst , refl

module L = PointedArrow p

abstract
  level : isOfHLevel 66 (typ A)
  level = isOfHLevelΣ 66 (isOfHLevelPlus 4 (hLevelEM ℤ/2 60)) λ u →
    isOfHLevel× 66 (isOfHLevelPlus 3 (isOfHLevelPath' 63 (hLevelEM ℤ/2 62) _ _))
      (isOfHLevel× 66 (isOfHLevelPlus 1 (isOfHLevelPath' 65 (hLevelEM ℤ/2 64) _ _))
        (isOfHLevelPath' 66 (hLevelEM ℤ/2 65) _ _))

module With {X : Pointed₀} (x : X →∙ U) (t : second ∘∙ x ≡ const∙ _ _)
  (s : fourth ∘∙ x ≡ const∙ _ _) (d : fifth ∘∙ x ≡ const∙ _ _) where
  private
    raw : typ X → typ A
    raw a = fst x a , (λ i → fst (t i) a) , (λ i → fst (s i) a) , (λ i → fst (d i) a)

    correction : typ A
    correction = fst x (pt X) , cong (fst second) (snd x) ∙ snd second ,
      cong (fst fourth) (snd x) ∙ snd fourth , cong (fst fifth) (snd x) ∙ snd fifth

    adjust : raw (pt X) ≡ correction
    adjust i = fst x (pt X) , nullhomotopy-at-basepoint (second ∘∙ x) t i ,
      nullhomotopy-at-basepoint (fourth ∘∙ x) s i , nullhomotopy-at-basepoint (fifth ∘∙ x) d i

    along : correction ≡ pt A
    along i = snd x i , compPath-filler' (cong (fst second) (snd x)) (snd second) (~ i) ,
      compPath-filler' (cong (fst fourth) (snd x)) (snd fourth) (~ i) ,
      compPath-filler' (cong (fst fifth) (snd x)) (snd fifth) (~ i)

  point : X →∙ A
  point = raw , adjust ∙ along

  abstract
    reads : p ∘∙ point ≡ x
    reads = ΣPathP (refl , sym (rUnit (cong fst (adjust ∙ along))) ∙ cong-∙ fst adjust along
      ∙ sym (lUnit (snd x)))

private
  module Model = With R (square 59 2 (0 , refl)) (square 59 4 (2 , refl))
    (∘∙-assoc (Sq⁺∙ 61 4) (Sq⁺∙ 60 1) R ∙ after-one 59 4 (1 , refl)) using (point; reads)

reference : Y₀ →∙ A
reference = Model.point

abstract
  reference-read : p ∘∙ reference ≡ R
  reference-read = Model.reads

  zero₂ : SqRed⁺ 60 2 ∣ p ∣₂ ≡ 0ₕ∙ 62
  zero₂ = cong ∣_∣₂ (constantPointed≡ (second ∘∙ p) (funExt λ a → fst (snd a)))

  zero₄ : SqRed⁺ 60 4 ∣ p ∣₂ ≡ 0ₕ∙ 64
  zero₄ = cong ∣_∣₂ (constantPointed≡ (fourth ∘∙ p) (funExt λ a → fst (snd (snd a))))

  zero₅ : SqRed⁺ 61 4 (SqRed⁺ 60 1 ∣ p ∣₂) ≡ 0ₕ∙ 65
  zero₅ = cong ∣_∣₂ (sym (∘∙-assoc (Sq⁺∙ 61 4) (Sq⁺∙ 60 1) p)
    ∙ constantPointed≡ (fifth ∘∙ p) (funExt λ a → snd (snd (snd a))))

h₂ : coHomRed 62 ℤ/2 L.Cofiber
h₂ = ∣ cofiber-extension∙ (fst p) (pt (K 62)) (fst second) (λ a → sym (fst (snd a))) ∣₂

h₄ : coHomRed 64 ℤ/2 L.Cofiber
h₄ = ∣ cofiber-extension∙ (fst p) (pt (K 64)) (fst fourth) (λ a → sym (fst (snd (snd a)))) ∣₂

h₅ : coHomRed 65 ℤ/2 L.Cofiber
h₅ = ∣ cofiber-extension∙ (fst p) (pt (K 65)) (fst fifth) (λ a → sym (snd (snd (snd a)))) ∣₂
