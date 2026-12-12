{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunGenerator where

open import Cubical.Foundations.Prelude
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import StemSeven.ProjectiveExtension using (L)
open import StemThree.TwoPrimaryReadout using (multiply)

private
  module RimRunArithmetic where
    -- The second divided square of the first divided square equals
    -- three times the fourth divided power. Pulling back to the
    -- circle bundle, multiplication by three acts as negation.
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Data.Int using (ℤ; pos; abs; ·lCancel)
    open import Cubical.Data.Nat using (isSetℕ; snotz; module PlusBis)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Fin.Base using (Fin)
    open import Cubical.Algebra.Group.Base using (GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom; makeIsGroupHom)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ; ℤ·≡·)
    open import Cubical.ZCohomology.RingStructure.RingLaws
    open import StemSeven.WordCoordinates using (D₁; D₄; encode; eighth)
    open import StemSeven.MiddleCoordinates using (D₂; D₃)
    open import StemSeven.JamesPowers using (mul; square; third; fourth)

    private
      G = coHomGr 8 L
      H = coHomGr 4 L
      e = fst eighth
      read = GroupIso→GroupHom e
      cup : GroupHom H G
      cup = (_⌣ D₂) , makeIsGroupHom (λ x y → rightDistr-⌣ 4 4 x y D₂)
      left : GroupHom (coHomGr 6 L) G
      left = (D₁ ⌣_) , makeIsGroupHom (leftDistr-⌣ 2 6 D₁)
      abstract
        assoc : D₁ ⌣ (D₁ ⌣ D₂) ≡ (D₁ ⌣ D₁) ⌣ D₂
        assoc = assoc-⌣ 2 2 4 D₁ D₁ D₂
          ∙ cong (λ p → subst (λ k → coHom k L) p ((D₁ ⌣ D₁) ⌣ D₂))
             (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 4)) refl) ∙ transportRefl _

        twelve : mul 2 (D₂ ⌣ D₂) ≡ mul 12 D₄
        twelve = sym (homPresℤ· cup D₂ (pos 2)) ∙ cong (fst cup) (sym (square (fst encode)))
          ∙ sym assoc ∙ cong (fst left) (third (fst encode))
          ∙ homPresℤ· left D₃ (pos 3) ∙ cong (mul 3) (fourth (fst encode))
          ∙ sym (multiply G D₄ 3 4)

        cancel : (u v : fst G) → mul 4 u ≡ mul 4 v → u ≡ v
        cancel u v p = isoFunInjective (fst e) u v
          (·lCancel (pos 4) (fst read u) (fst read v)
            (ℤ·≡· (pos 4) (fst read u) ∙ sym (homPresℤ· read u (pos 4))
              ∙ cong (fst read) p ∙ homPresℤ· read v (pos 4)
              ∙ sym (ℤ·≡· (pos 4) (fst read v))) (λ q → snotz (cong abs q)))

    abstract
      triple : (b : coHom 8 L) → D₂ ⌣ D₂ ≡ b +ₕ b → b ≡ mul 3 D₄
      triple b eq = cancel b _ (multiply G b 2 2
        ∙ cong (mul 2) (cong (b +ₕ_) (rUnitₕ 8 b) ∙ sym eq)
        ∙ twelve ∙ multiply G D₄ 4 3)

-- The composite operation detects the fourth divided power up to
-- a unit on the circle bundle. Its multiples exhaust H⁸.
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.WordCoordinates using (D₄)
open import StemSeven.MiddleCoordinates using (D₂)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.MooreJamesMiddle using (class₄; equivalence₄; annihilate₄)
open import StemSeven.JamesPowers using (mul)
open RimRunArithmetic using (triple)

π : R → L
π = fst

private
  G = coHomGr 8 R
  e = fst equivalence₄
  abstract
    recover : class₄ ≡ mul 3 (mul 3 class₄)
    recover = sym (rUnitₕ 8 class₄)
      ∙ cong (class₄ +ₕ_) (sym (multiply G class₄ 2 4
        ∙ cong (mul 2) (annihilate₄ class₄) ∙ rUnitℤ· G (pos 2)))
      ∙ multiply G class₄ 3 3

abstract
  generate : (b : coHom 8 L) → D₂ ⌣ D₂ ≡ b +ₕ b → (z : coHom 8 R) →
    Σ[ k ∈ ℕ ] z ≡ mul k (coHomFun 8 π b)
  generate b p z = (i · 3) ,
    (sym (secEq e z) ∙ cong (mul i) (recover ∙ cong (mul 3)
      (sym (cong (coHomFun 8 π) (triple b p) ∙ homPresℤ· (coHomMorph 8 π) D₄ (pos 3))))
      ∙ sym (multiply G (coHomFun 8 π b) i 3))
    where
      i : ℕ
      i = fst (invEq e z)
