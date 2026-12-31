{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerForms where

-- Normalize both cohomology classes together, keeping the two
-- boundary coefficients. A change in the comparison path can add a
-- multiple of Sq³v to the fourth coefficient.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙; _+ₕ∙_)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
open import AdamsTerms using (H)
open IsGroupHom

open import TowerProbe using (G)
open import FibreBinaryBoundary using (scale)
open import ProbeWideMark using (W)
open import ProbeR43Fibre using (τ; ι)
open import ProbeR43Primary using (source)
open import ProbeR43NormalForm using (Form; unique)
import ProbeProjectiveCoordinates as C
open import ProbeLowerComplement using (A; B; shift₃; shift₄; Small; Clear; small; clear;
  Reduced₃; Reduced₄; reduce₃; reduce₄; unique₃; unique₄)

R = fst (H W 53)
S = fst (H W 54)
pull₃ = coHomFun∙ {G = ℤ/2} 53 source
pull₄ = coHomFun∙ {G = ℤ/2} 54 source
Reduced : R → S → Type
Reduced a b = Σ[ z ∈ Form a b ] Reduced₃ (fst (fst z)) × Reduced₄ (fst (snd (fst z)))

private
  module Translation (n : ℕ) where
    module V = AbGroupStr (snd (H W n))
    f = coHomHom∙ {G = ℤ/2} n source
    abstract
      move : (x y : fst (H G n)) (z : fst (H W n)) →
        fst f (x +ₕ∙ y) V.+ z ≡ (fst f x V.+ z) V.+ fst f y
      move x y z = cong (V._+ z) (pres· (snd f) x y)
        ∙ sym (V.+Assoc _ _ _) ∙ cong (fst f x V.+_) (V.+Comm _ _) ∙ V.+Assoc _ _ _

  shift-form : {a : R} {b : S} → Form a b → (c : A) (d : B) → Form (a +ₕ∙ pull₃ c) (b +ₕ∙ pull₄ d)
  shift-form ((x , y , i , j) , p , q) c d = (x +ₕ∙ c , y +ₕ∙ d , i , j) ,
    (Translation.move 53 x c (scale W 53 τ i) ∙ cong (_+ₕ∙ pull₃ c) p) ,
    (Translation.move 54 y d (scale W 54 (SqRed⁺ 53 1 τ) j +ₕ∙ scale W 54 ι i) ∙ cong (_+ₕ∙ pull₄ d) q)

Adjustment : R → S → Type
Adjustment a b = Σ[ c ∈ A ] Σ[ d ∈ B ] Small c × Clear d × Reduced (a +ₕ∙ pull₃ c) (b +ₕ∙ pull₄ d)

abstract
  adjust : (a : R) (b : S) → Form a b → Adjustment a b
  adjust a b z@((x , y , i , j) , p , q) = shift₃ x , shift₄ y , small x , clear y ,
    shift-form z (shift₃ x) (shift₄ y) , reduce₃ x , reduce₄ y

  recover : (a : R) (b : S) → Reduced a b → (c : A) (d : B) (t : Bool) → Small c → Clear d →
    Reduced (a +ₕ∙ pull₃ c) (b +ₕ∙ pull₄ (d +ₕ∙ scale G 54 C.w t)) →
    (c ≡ 0ₕ∙ 53) × (d ≡ 0ₕ∙ 54)
  recover a b (z@((x , y , i , j) , p , q) , f , g) c d t u v (z′ , f′ , g′) =
    unique₃ x c f (subst Reduced₃ (cong (λ h → fst (fst h)) path) f′) u ,
    unique₄ y d t g (subst Reduced₄ (cong (λ h → fst (snd (fst h))) path) g′) v
    where
    path : z′ ≡ shift-form z c (d +ₕ∙ scale G 54 C.w t)
    path = unique _ _ z′ _
