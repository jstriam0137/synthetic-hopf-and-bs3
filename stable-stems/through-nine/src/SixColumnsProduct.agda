{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixColumnsProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import SixColumnsWords
import SixColumnsTest as Test
open PlusBis

private
  S = S₊ 5
  u : S → coHomK 5
  u = ∣_∣ₕ

private
  A B C : coHom 5 Three
  A = ST.∣ (λ p → u (fst p)) ∣₂
  B = ST.∣ (λ p → u (fst (snd p))) ∣₂
  C = ST.∣ (λ p → u (snd (snd p))) ∣₂

  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 10
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 5} {m = 5})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 5 5 (u (merid a j)) t)) k i

  sqA : A ⌣ A ≡ 0ₕ 10
  sqA = cong ST.∣_∣₂ (funExt λ p → sq (fst p))
  sqB : B ⌣ B ≡ 0ₕ 10
  sqB = cong ST.∣_∣₂ (funExt λ p → sq (fst (snd p)))
  sqC : C ⌣ C ≡ 0ₕ 10
  sqC = cong ST.∣_∣₂ (funExt λ p → sq (snd (snd p)))

  agree₂ : (x y : coHom 5 Three) → x ⌣ y ≡ -ₕ (y ⌣ x)
  agree₂ x y = gradedComm-⌣ 5 5 x y ∙ -ₕ^-OddOdd 5 5 refl refl _
    ∙ cong -ₕ_ (cong (λ p → subst (λ n → coHom n Three) p (y ⌣ x))
      (isSetℕ _ _ (+'-comm 5 5) refl) ∙ transportRefl _)

  T : coHom 5 Three → coHom 5 Three → coHom 5 Three → coHom 15 Three
  T x y z = x ⌣ (y ⌣ z)
  reassoc : (x y z : coHom 5 Three) → T x y z ≡ (x ⌣ y) ⌣ z
  reassoc x y z = assoc-⌣ 5 5 5 x y z
    ∙ cong (λ p → subst (λ k → coHom k Three) p ((x ⌣ y) ⌣ z))
        (isSetℕ _ _ (sym (+'-assoc 5 5 5)) refl) ∙ transportRefl _
  swap : (x y z : coHom 5 Three) → T x y z ≡ -ₕ (T y x z)
  swap x y z = reassoc x y z ∙ cong (_⌣ z) (agree₂ x y)
    ∙ sym (-ₕDistₗ 10 5 (y ⌣ x) z) ∙ cong -ₕ_ (sym (reassoc y x z))
  endSwap : (x y z : coHom 5 Three) → T x y z ≡ -ₕ (T x z y)
  endSwap x y z = cong (x ⌣_) (agree₂ y z) ∙ sym (-ₕDistᵣ 5 10 x (z ⌣ y))
  repeatL : (x y : coHom 5 Three) → x ⌣ x ≡ 0ₕ 10 → T x x y ≡ 0ₕ 15
  repeatL x y q = reassoc x x y ∙ cong (_⌣ y) q ∙ 0ₕ-⌣ 10 5 y
  repeatR : (x y : coHom 5 Three) → y ⌣ y ≡ 0ₕ 10 → T x y y ≡ 0ₕ 15
  repeatR x y q = cong (x ⌣_) q ∙ ⌣-0ₕ 5 10 x

  top = T A B C
  pair-class = (A ⌣ B) +ₕ ((A ⌣ C) +ₕ (B ⌣ C))

  row : (x : coHom 5 Three) → x ⌣ pair-class ≡ T x A B +ₕ (T x A C +ₕ T x B C)
  row x = leftDistr-⌣ 5 10 x _ _ ∙ cong (T x A B +ₕ_) (leftDistr-⌣ 5 10 x _ _)

  rowA : A ⌣ pair-class ≡ top
  rowA = row A ∙ cong₂ _+ₕ_ (repeatL A B sqA) (cong (_+ₕ top) (repeatL A C sqA) ∙ lUnitₕ 15 top) ∙ lUnitₕ 15 top
  repeatOuter : (x y : coHom 5 Three) → x ⌣ x ≡ 0ₕ 10 → T x y x ≡ 0ₕ 15
  repeatOuter x y q = swap x y x ∙ cong -ₕ_ (repeatR y x q) ∙ GroupTheory.inv1g (coHomGr 15 Three)
  rowB : B ⌣ pair-class ≡ -ₕ top
  rowB = row B ∙ cong₂ _+ₕ_ (repeatOuter B A sqB)
    (cong₂ _+ₕ_ (swap B A C) (repeatL B C sqB) ∙ rUnitₕ 15 _) ∙ lUnitₕ 15 _
  rowC : C ⌣ pair-class ≡ top
  rowC = row C ∙ cong₂ _+ₕ_ (swap C A B ∙ cong -ₕ_ (endSwap A C B)
    ∙ GroupTheory.invInv (coHomGr 15 Three) top)
    (cong₂ _+ₕ_ (repeatOuter C A sqC) (repeatOuter C B sqC)
    ∙ rUnitₕ 15 (0ₕ 15)) ∙ rUnitₕ 15 top

  oneQ : (z : S) → quadratic (z J.∷ J.[]) ≡ 0ₖ 10
  oneQ z = rUnitₖ 10 _ ∙ ⌣ₖ-0ₖ 5 5 (u z)
  oneC : (z : S) → cubic (z J.∷ J.[]) ≡ 0ₖ 15
  oneC z = rUnitₖ 15 _ ∙ ⌣ₖ-0ₖ 5 10 (u z)
  twoC : (y z : S) → cubic (y J.∷ z J.∷ J.[]) ≡ 0ₖ 15
  twoC y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (oneQ z) ∙ ⌣ₖ-0ₖ 5 10 _) (oneC z) ∙ rUnitₖ 15 _

  pullL : ST.∣ (λ x → linear (word₃ x)) ∣₂ ≡ A +ₕ (B +ₕ C)
  pullL = cong ST.∣_∣₂ (funExt λ { (x , y , z) → cong (u x +ₖ_) (cong (u y +ₖ_) (one z)) })
  pullQ : ST.∣ (λ x → quadratic (word₃ x)) ∣₂ ≡ pair-class
  pullQ = cong ST.∣_∣₂ (funExt λ { (x , y , z) →
    cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (cong (u y +ₖ_) (one z)) ∙ leftDistr-⌣ₖ 5 5 (u x) (u y) (u z))
      (two y z) ∙ sym (assocₖ 10 _ _ _) })
  pullC : ST.∣ (λ x → cubic (word₃ x)) ∣₂ ≡ top
  pullC = cong ST.∣_∣₂ (funExt λ { (x , y , z) → cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (two y z))
    (twoC y z) ∙ rUnitₖ 15 _ })

  -- The three surviving shuffles contribute +1, −1 and +1.
  product : ST.∣ (λ p → linear (word₃ p) ⌣ₖ quadratic (word₃ p)) ∣₂ ≡
    ST.∣ (λ p → cubic (word₃ p)) ∣₂
  product = cong₂ _⌣_ pullL pullQ
    ∙ rightDistr-⌣ 5 10 A (B +ₕ C) pair-class
    ∙ cong (A ⌣ pair-class +ₕ_) (rightDistr-⌣ 5 10 B C pair-class)
    ∙ cong₂ _+ₕ_ rowA (cong₂ _+ₕ_ rowB rowC ∙ lCancelₕ 15 top)
    ∙ rUnitₕ 15 top ∙ sym pullC

abstract
  mixed : ST.∣ (λ w → linear w ⌣ₖ quadratic w) ∣₂ ≡ ST.∣ cubic ∣₂
  mixed = Test.three (λ w → linear w ⌣ₖ quadratic w) cubic product
