{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixLetterProduct where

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
import JamesWordClasses
open JamesWordClasses.At 4
import SixLetterTest as Test
open PlusBis

private
  S = S₊ 6
  u : S → coHomK 6
  u = ∣_∣ₕ

private
  A B C : coHom 6 Three
  A = ST.∣ (λ p → u (fst p)) ∣₂
  B = ST.∣ (λ p → u (fst (snd p))) ∣₂
  C = ST.∣ (λ p → u (snd (snd p))) ∣₂

  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 12
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 6} {m = 6})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 6 6 (u (merid a j)) t)) k i

  sqA : A ⌣ A ≡ 0ₕ 12
  sqA = cong ST.∣_∣₂ (funExt λ p → sq (fst p))
  sqB : B ⌣ B ≡ 0ₕ 12
  sqB = cong ST.∣_∣₂ (funExt λ p → sq (fst (snd p)))
  sqC : C ⌣ C ≡ 0ₕ 12
  sqC = cong ST.∣_∣₂ (funExt λ p → sq (snd (snd p)))

  agree₂ : (x y : coHom 6 Three) → x ⌣ y ≡ y ⌣ x
  agree₂ x y = gradedComm-⌣ 6 6 x y ∙ -ₕ^-EvenEven 6 6 refl refl _
    ∙ (cong (λ p → subst (λ n → coHom n Three) p (y ⌣ x))
      (isSetℕ _ _ (+'-comm 6 6) refl) ∙ transportRefl _)

  T : coHom 6 Three → coHom 6 Three → coHom 6 Three → coHom 18 Three
  T x y z = x ⌣ (y ⌣ z)
  reassoc : (x y z : coHom 6 Three) → T x y z ≡ (x ⌣ y) ⌣ z
  reassoc x y z = assoc-⌣ 6 6 6 x y z
    ∙ cong (λ p → subst (λ k → coHom k Three) p ((x ⌣ y) ⌣ z))
        (isSetℕ _ _ (sym (+'-assoc 6 6 6)) refl) ∙ transportRefl _
  swap : (x y z : coHom 6 Three) → T x y z ≡ T y x z
  swap x y z = reassoc x y z ∙ cong (_⌣ z) (agree₂ x y)
    ∙ sym (reassoc y x z)
  endSwap : (x y z : coHom 6 Three) → T x y z ≡ T x z y
  endSwap x y z = cong (x ⌣_) (agree₂ y z)
  repeatL : (x y : coHom 6 Three) → x ⌣ x ≡ 0ₕ 12 → T x x y ≡ 0ₕ 18
  repeatL x y q = reassoc x x y ∙ cong (_⌣ y) q ∙ 0ₕ-⌣ 12 6 y
  repeatR : (x y : coHom 6 Three) → y ⌣ y ≡ 0ₕ 12 → T x y y ≡ 0ₕ 18
  repeatR x y q = cong (x ⌣_) q ∙ ⌣-0ₕ 6 12 x

  top = T A B C
  pair-class = (A ⌣ B) +ₕ ((A ⌣ C) +ₕ (B ⌣ C))

  row : (x : coHom 6 Three) → x ⌣ pair-class ≡ T x A B +ₕ (T x A C +ₕ T x B C)
  row x = leftDistr-⌣ 6 12 x _ _ ∙ cong (T x A B +ₕ_) (leftDistr-⌣ 6 12 x _ _)

  rowA : A ⌣ pair-class ≡ top
  rowA = row A ∙ cong₂ _+ₕ_ (repeatL A B sqA) (cong (_+ₕ top) (repeatL A C sqA) ∙ lUnitₕ 18 top) ∙ lUnitₕ 18 top
  repeatOuter : (x y : coHom 6 Three) → x ⌣ x ≡ 0ₕ 12 → T x y x ≡ 0ₕ 18
  repeatOuter x y q = swap x y x ∙ repeatR y x q
  rowB : B ⌣ pair-class ≡ top
  rowB = row B ∙ cong₂ _+ₕ_ (repeatOuter B A sqB)
    (cong₂ _+ₕ_ (swap B A C) (repeatL B C sqB) ∙ rUnitₕ 18 _) ∙ lUnitₕ 18 _
  rowC : C ⌣ pair-class ≡ top
  rowC = row C ∙ cong₂ _+ₕ_ (swap C A B ∙ endSwap A C B)
    (cong₂ _+ₕ_ (repeatOuter C A sqC) (repeatOuter C B sqC)
    ∙ rUnitₕ 18 (0ₕ 18)) ∙ rUnitₕ 18 top

  oneQ : (z : S) → quadratic (z J.∷ J.[]) ≡ 0ₖ 12
  oneQ z = rUnitₖ 12 _ ∙ ⌣ₖ-0ₖ 6 6 (u z)
  oneC : (z : S) → cubic (z J.∷ J.[]) ≡ 0ₖ 18
  oneC z = rUnitₖ 18 _ ∙ ⌣ₖ-0ₖ 6 12 (u z)
  twoC : (y z : S) → cubic (y J.∷ z J.∷ J.[]) ≡ 0ₖ 18
  twoC y z = cong₂ _+ₖ_ (cong (u y ⌣ₖ_) (oneQ z) ∙ ⌣ₖ-0ₖ 6 12 _) (oneC z) ∙ rUnitₖ 18 _

  pullL : ST.∣ (λ x → linear (word₃ x)) ∣₂ ≡ A +ₕ (B +ₕ C)
  pullL = cong ST.∣_∣₂ (funExt λ { (x , y , z) → cong (u x +ₖ_) (cong (u y +ₖ_) (one z)) })
  pullQ : ST.∣ (λ x → quadratic (word₃ x)) ∣₂ ≡ pair-class
  pullQ = cong ST.∣_∣₂ (funExt λ { (x , y , z) →
    cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (cong (u y +ₖ_) (one z)) ∙ leftDistr-⌣ₖ 6 6 (u x) (u y) (u z))
      (two y z) ∙ sym (assocₖ 12 _ _ _) })
  pullC : ST.∣ (λ x → cubic (word₃ x)) ∣₂ ≡ top
  pullC = cong ST.∣_∣₂ (funExt λ { (x , y , z) → cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (two y z))
    (twoC y z) ∙ rUnitₖ 18 _ })

  -- The three surviving shuffles contribute +1 each.
  product : ST.∣ (λ p → linear (word₃ p) ⌣ₖ quadratic (word₃ p)) ∣₂ ≡
    (λ (z : coHom 18 Three) → z +ₕ (z +ₕ z)) ST.∣ (λ p → cubic (word₃ p)) ∣₂
  product = cong₂ _⌣_ pullL pullQ
    ∙ rightDistr-⌣ 6 12 A (B +ₕ C) pair-class
    ∙ cong (A ⌣ pair-class +ₕ_) (rightDistr-⌣ 6 12 B C pair-class)
    ∙ cong₂ _+ₕ_ rowA (cong₂ _+ₕ_ rowB rowC)
    ∙ cong (λ z → z +ₕ (z +ₕ z)) (sym pullC)

abstract
  mixed : ST.∣ (λ w → linear w ⌣ₖ quadratic w) ∣₂ ≡ (λ (z : coHom 18 Words) → z +ₕ (z +ₕ z)) ST.∣ cubic ∣₂
  mixed = Test.three (λ w → linear w ⌣ₖ quadratic w) (λ w → cubic w +ₖ (cubic w +ₖ cubic w)) product
