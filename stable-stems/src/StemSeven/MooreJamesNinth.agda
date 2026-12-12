{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreJamesNinth where

-- The Euler class divides the bottom class, since the latter
-- restricts to zero. Multiplication by the bottom class is injective
-- in degree eight, so Gysin also gives H⁹(R) = 0.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (snotz; isSetℕ; module PlusBis)
open import Cubical.Data.Int using (ℤ; pos; abs; ·rCancel)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ; ℤ·≡·)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import StemSeven.ProjectiveExtension using (L)
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.JamesPowers using (fifth)
open import StemSeven.WordCoordinates
open import StemSeven.MooreJamesGysin using (second; module Bundle)
open PlusBis

private
  column : GroupHom (coHomGr 8 L) (coHomGr 10 L)
  column = (D₁ ⌣_) , makeIsGroupHom (leftDistr-⌣ 2 8 D₁)
  read = GroupIso→GroupHom (fst tenth)
  coord = compGroupHom column read

  abstract
    five : fst coord D₄ ≡ pos 5
    five = cong (fst read) (fifth (fst encode))
      ∙ homPresℤ· read D₅ (pos 5)
      ∙ cong (pos 5 ℤ[ ℤGroup ]·_) (snd tenth) ∙ rUnitℤ·ℤ (pos 5)

    injective : isInjective column
    injective x p = q ∙ cong (_ℤ[ coHomGr 8 L ]· D₄)
      (·rCancel (fst coord D₄) k (pos 0)
        (ℤ·≡· k (fst coord D₄) ∙ sym (homPresℤ· coord D₄ k)
          ∙ cong (fst coord) (sym q) ∙ cong (fst read) p ∙ IsGroupHom.pres1 (snd read))
        (λ e → snotz (cong abs (sym five ∙ e))))
      where
      k : ℤ
      k = fst (generated 8 D₄ eighth x)
      q : x ≡ k ℤ[ coHomGr 8 L ]· D₄
      q = snd (generated 8 D₄ eighth x)

    reorder : (y : coHom 0 L) (a : coHom 2 L) (x : coHom 8 L) →
      (y ⌣ a) ⌣ x ≡ y ⌣ (x ⌣ a)
    reorder y a x = sym (assoc-⌣ 0 2 8 y a x
      ∙ cong (λ p → subst (λ n → coHom n L) p ((y ⌣ a) ⌣ x))
        (isSetℕ _ _ (sym (+'-assoc 0 2 8)) refl)
      ∙ transportRefl _) ∙ cong (y ⌣_) (gradedComm-⌣ 2 8 a x
        ∙ cong (λ p → subst (λ n → coHom n L) p (x ⌣ a))
          (isSetℕ _ _ (+'-comm 8 2) refl)
        ∙ transportRefl _)

    euler : isInjective (Bundle.⌣-hom 8)
    euler x p = injective x (PT.rec (ST.squash₂ _ _)
      (λ { (y , q) → cong (_⌣ x) (sym q) ∙ reorder y Bundle.e x
        ∙ cong (y ⌣_) p ∙ ⌣-0ₕ 0 10 y })
      (Bundle.Ker-p⊂Im-⌣e 0 D₁ (second _)))

abstract
  vanish : (x : coHom 9 R) → x ≡ 0ₕ 9
  vanish x = PT.rec (ST.squash₂ _ _) (λ { (y , p) →
    sym p ∙ cong (fst (Bundle.p-hom 9)) (ninth y) ∙ IsGroupHom.pres1 (snd (Bundle.p-hom 9)) })
    (Bundle.KerSusp∘ϕ⊂Im-p 7 x
      (euler _ (Bundle.Im-Susp∘ϕ⊂Ker-⌣e 7 _ PT.∣ x , refl ∣₁)))
