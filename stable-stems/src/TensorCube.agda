{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TensorCube where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
open PlusBis

-- The integral coefficient of the product of three square-zero classes
-- of degree two. Swapping the first two factors uses associativity with
-- its degree transport made explicit.
module On (X : Type₀) where
  private
    H = coHom 2 X
    K = coHom 6 X

    T : H → H → H → K
    T x y z = x ⌣ (y ⌣ z)

    dbl : K → K
    dbl v = v +ₕ v

    abstract
      commute : (a b : H) → a ⌣ b ≡ b ⌣ a
      commute a b = gradedComm'-⌣ 2 2 a b ∙ positive _ ∙ transportRefl _
        where
        positive : (z : coHom 4 X) → (-ₕ'^ 2 · 2) z ≡ z
        positive = ST.elim (λ _ → ST.isSetPathImplicit)
          (λ f → cong ST.∣_∣₂ (funExt λ t → -ₖ'-gen-inl-left 2 2 tt (inl tt) (f t)))

      reassoc : (x y z : H) → T x y z ≡ (x ⌣ y) ⌣ z
      reassoc x y z = assoc-⌣ 2 2 2 x y z
        ∙ cong (λ p → subst (λ k → coHom k X) p ((x ⌣ y) ⌣ z))
            (isSetℕ _ _ (sym (+'-assoc 2 2 2)) refl) ∙ transportRefl _

      swap : (x y z : H) → T x y z ≡ T y x z
      swap x y z = reassoc x y z ∙ cong (_⌣ z) (commute x y) ∙ sym (reassoc y x z)

      square : (y z : H) → y ⌣ y ≡ 0ₕ 4 → z ⌣ z ≡ 0ₕ 4 →
        (y +ₕ z) ⌣ (y +ₕ z) ≡ (y ⌣ z) +ₕ (y ⌣ z)
      square y z yy zz = leftDistr-⌣ 2 2 (y +ₕ z) y z
        ∙ cong₂ _+ₕ_ (rightDistr-⌣ 2 2 y z y) (rightDistr-⌣ 2 2 y z z)
        ∙ cong₂ _+ₕ_ (cong (_+ₕ (z ⌣ y)) yy ∙ lUnitₕ 4 (z ⌣ y))
                     (cong ((y ⌣ z) +ₕ_) zz ∙ rUnitₕ 4 (y ⌣ z))
        ∙ cong (_+ₕ (y ⌣ z)) (commute z y)

      erase : (x r u : H) → x ⌣ x ≡ 0ₕ 4 → T x (x +ₕ r) u ≡ T x r u
      erase x r u xx = cong (x ⌣_) (rightDistr-⌣ 2 2 x r u)
        ∙ leftDistr-⌣ 2 4 x (x ⌣ u) (r ⌣ u)
        ∙ cong (_+ₕ T x r u) (reassoc x x u ∙ cong (_⌣ u) xx ∙ 0ₕ-⌣ 4 2 u)
        ∙ lUnitₕ 6 (T x r u)

      row : (s x y z : H) → s ≡ x +ₕ (y +ₕ z) →
        x ⌣ x ≡ 0ₕ 4 → y ⌣ y ≡ 0ₕ 4 → z ⌣ z ≡ 0ₕ 4 →
        T x s s ≡ dbl (T x y z)
      row s x y z p xx yy zz = let r = y +ₕ z in
        cong (λ a → T x a a) p ∙ erase x r (x +ₕ r) xx
        ∙ cong (x ⌣_) (commute r (x +ₕ r)) ∙ erase x r r xx
        ∙ cong (x ⌣_) (square y z yy zz) ∙ leftDistr-⌣ 2 4 x (y ⌣ z) (y ⌣ z)

      six : (a : K) → dbl a +ₕ (dbl a +ₕ dbl a) ≡ pos 6 ℤ[ coHomGr 6 X ]· a
      six a = sym (assocₕ 6 a a (dbl a +ₕ dbl a))
        ∙ cong (λ v → a +ₕ (a +ₕ v)) (sym (assocₕ 6 a a (dbl a))
          ∙ cong (λ v → a +ₕ (a +ₕ (a +ₕ v))) (sym (rUnitₕ 6 a)))

  abstract
    expand : (x y z : coHom 2 X) →
      x ⌣ x ≡ 0ₕ 4 → y ⌣ y ≡ 0ₕ 4 → z ⌣ z ≡ 0ₕ 4 →
      let s = x +ₕ (y +ₕ z) in s ⌣ (s ⌣ s) ≡ pos 6 ℤ[ coHomGr 6 X ]· (x ⌣ (y ⌣ z))
    expand x y z xx yy zz = let s = x +ₕ (y +ₕ z) in
      rightDistr-⌣ 2 4 x (y +ₕ z) (s ⌣ s)
      ∙ cong (T x s s +ₕ_) (rightDistr-⌣ 2 4 y z (s ⌣ s))
      ∙ cong₂ _+ₕ_ (row s x y z refl xx yy zz) (cong₂ _+ₕ_
        (row s y x z (assocₕ 2 x y z ∙ cong (_+ₕ z) (commₕ 2 x y)
          ∙ sym (assocₕ 2 y x z)) yy xx zz ∙ cong dbl (swap y x z))
        (row s z x y (assocₕ 2 x y z ∙ commₕ 2 (x +ₕ y) z) zz xx yy
          ∙ cong dbl (swap z x y ∙ cong (x ⌣_) (commute z y))))
      ∙ six (T x y z)
