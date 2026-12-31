{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EightLetterProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
import JamesWordClasses
open JamesWordClasses.At 6
import EightLetterTest as Test
open PlusBis

private
  S = S₊ 8
  u : S → coHomK 8
  u = ∣_∣ₕ

private
  A B C : coHom 8 Three
  A = ST.∣ (λ p → u (fst p)) ∣₂
  B = ST.∣ (λ p → u (fst (snd p))) ∣₂
  C = ST.∣ (λ p → u (snd (snd p))) ∣₂

  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 16
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 8} {m = 8})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 8 8 (u (merid a j)) t)) k i

  sqA : A ⌣ A ≡ 0ₕ 16
  sqA = cong ST.∣_∣₂ (funExt λ p → sq (fst p))
  sqB : B ⌣ B ≡ 0ₕ 16
  sqB = cong ST.∣_∣₂ (funExt λ p → sq (fst (snd p)))
  sqC : C ⌣ C ≡ 0ₕ 16
  sqC = cong ST.∣_∣₂ (funExt λ p → sq (snd (snd p)))

  agree₂ : (x y : coHom 8 Three) → x ⌣ y ≡ y ⌣ x
  agree₂ x y = gradedComm-⌣ 8 8 x y ∙ -ₕ^-EvenEven 8 8 refl refl _
    ∙ (cong (λ p → subst (λ n → coHom n Three) p (y ⌣ x))
      (isSetℕ _ _ (+'-comm 8 8) refl) ∙ transportRefl _)

  T : coHom 8 Three → coHom 8 Three → coHom 8 Three → coHom 24 Three
  T x y z = x ⌣ (y ⌣ z)
  reassoc : (x y z : coHom 8 Three) → T x y z ≡ (x ⌣ y) ⌣ z
  reassoc x y z = assoc-⌣ 8 8 8 x y z
    ∙ cong (λ p → subst (λ k → coHom k Three) p ((x ⌣ y) ⌣ z))
        (isSetℕ _ _ (sym (+'-assoc 8 8 8)) refl) ∙ transportRefl _
  swap : (x y z : coHom 8 Three) → T x y z ≡ T y x z
  swap x y z = reassoc x y z ∙ cong (_⌣ z) (agree₂ x y)
    ∙ sym (reassoc y x z)
  endSwap : (x y z : coHom 8 Three) → T x y z ≡ T x z y
  endSwap x y z = cong (x ⌣_) (agree₂ y z)
  repeatL : (x y : coHom 8 Three) → x ⌣ x ≡ 0ₕ 16 → T x x y ≡ 0ₕ 24
  repeatL x y q = reassoc x x y ∙ cong (_⌣ y) q ∙ 0ₕ-⌣ 16 8 y
  repeatR : (x y : coHom 8 Three) → y ⌣ y ≡ 0ₕ 16 → T x y y ≡ 0ₕ 24
  repeatR x y q = cong (x ⌣_) q ∙ ⌣-0ₕ 8 16 x

  top = T A B C
  pair-class = (A ⌣ B) +ₕ ((A ⌣ C) +ₕ (B ⌣ C))

  row : (x : coHom 8 Three) → x ⌣ pair-class ≡ T x A B +ₕ (T x A C +ₕ T x B C)
  row x = leftDistr-⌣ 8 16 x _ _ ∙ cong (T x A B +ₕ_) (leftDistr-⌣ 8 16 x _ _)

  rowA : A ⌣ pair-class ≡ top
  rowA = row A ∙ cong₂ _+ₕ_ (repeatL A B sqA) (cong (_+ₕ top) (repeatL A C sqA) ∙ lUnitₕ 24 top) ∙ lUnitₕ 24 top
  repeatOuter : (x y : coHom 8 Three) → x ⌣ x ≡ 0ₕ 16 → T x y x ≡ 0ₕ 24
  repeatOuter x y q = swap x y x ∙ repeatR y x q
  rowB : B ⌣ pair-class ≡ top
  rowB = row B ∙ cong₂ _+ₕ_ (repeatOuter B A sqB)
    (cong₂ _+ₕ_ (swap B A C) (repeatL B C sqB) ∙ rUnitₕ 24 _) ∙ lUnitₕ 24 _
  rowC : C ⌣ pair-class ≡ top
  rowC = row C ∙ cong₂ _+ₕ_ (swap C A B ∙ endSwap A C B)
    (cong₂ _+ₕ_ (repeatOuter C A sqC) (repeatOuter C B sqC)
    ∙ rUnitₕ 24 (0ₕ 24)) ∙ rUnitₕ 24 top

  oneQ : (z : S) → quadratic (z J.∷ J.[]) ≡ 0ₖ 16
  oneQ z = rUnitₖ 16 _ ∙ ⌣ₖ-0ₖ 8 8 (u z)
  oneC : (z : S) → cubic (z J.∷ J.[]) ≡ 0ₖ 24
  oneC z = rUnitₖ 24 _ ∙ ⌣ₖ-0ₖ 8 16 (u z)
  twoC : (y z : S) → cubic (y J.∷ z J.∷ J.[]) ≡ 0ₖ 24
  twoC y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (oneQ z) ∙ ⌣ₖ-0ₖ 8 16 _) (oneC z) ∙ rUnitₖ 24 _

  pullL : ST.∣ (λ x → linear (word₃ x)) ∣₂ ≡ A +ₕ (B +ₕ C)
  pullL = cong ST.∣_∣₂ (funExt λ { (x , y , z) → cong (u x +ₖ_) (cong (u y +ₖ_) (one z)) })
  pullQ : ST.∣ (λ x → quadratic (word₃ x)) ∣₂ ≡ pair-class
  pullQ = cong ST.∣_∣₂ (funExt λ { (x , y , z) →
    cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (cong (u y +ₖ_) (one z)) ∙ leftDistr-⌣ₖ 8 8 (u x) (u y) (u z))
      (two y z) ∙ sym (assocₖ 16 _ _ _) })
  pullC : ST.∣ (λ x → cubic (word₃ x)) ∣₂ ≡ top
  pullC = cong ST.∣_∣₂ (funExt λ { (x , y , z) → cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (two y z))
    (twoC y z) ∙ rUnitₖ 24 _ })

  -- The three surviving shuffles contribute +1 each.
  product : ST.∣ (λ p → linear (word₃ p) ⌣ₖ quadratic (word₃ p)) ∣₂ ≡
    (λ (z : coHom 24 Three) → z +ₕ (z +ₕ z)) ST.∣ (λ p → cubic (word₃ p)) ∣₂
  product = cong₂ _⌣_ pullL pullQ
    ∙ rightDistr-⌣ 8 16 A (B +ₕ C) pair-class
    ∙ cong (A ⌣ pair-class +ₕ_) (rightDistr-⌣ 8 16 B C pair-class)
    ∙ cong₂ _+ₕ_ rowA (cong₂ _+ₕ_ rowB rowC)
    ∙ cong (λ z → z +ₕ (z +ₕ z)) (sym pullC)

abstract
  mixed : ST.∣ (λ w → linear w ⌣ₖ quadratic w) ∣₂ ≡ (λ (z : coHom 24 Words) → z +ₕ (z +ₕ z)) ST.∣ cubic ∣₂
  mixed = Test.three (λ w → linear w ⌣ₖ quadratic w) (λ w → cubic w +ₖ (cubic w +ₖ cubic w)) product
