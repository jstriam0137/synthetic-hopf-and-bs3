{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddWordFourth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ; module PlusBis)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory; ℤ·isHom)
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
open import StemSeven.JamesPowers using (mul; mulK; represented; right)
import StemSeven.JamesInduction as Ind
open PlusBis


-- On words with five-dimensional letters, the mixed product D₁D₂
-- is D₃. Expanding D₂² after adding one letter gives 2D₄.
open import SixColumnsWords using (Words; linear; quadratic; cubic)
open import SixColumnsProduct using (mixed)
import EvenWordSquare
module Ten = EvenWordSquare.Words 8

private
  S = S₊ 5
  u : S → coHomK 5
  u = ∣_∣ₕ

next : (n : ℕ) → (Words → coHomK n) → Words → coHomK (5 +' n)
next n f J.[] = 0ₖ _
next n f (x J.∷ w) = (u x ⌣ₖ f w) +ₖ next n f w
next n f (J.unit w i) = (sym (lUnitₖ _ (next n f w)) ∙ cong (_+ₖ next n f w)
  (sym (0ₖ-⌣ₖ 5 n (f w)))) i

quartic : Words → coHomK 20
quartic = next 15 cubic

private
  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 10
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 5} {m = 5})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 5 5 (u (merid a j)) t)) k i


abstract
  commute : {A : Type₀} (x y : coHom 10 A) → x ⌣ y ≡ y ⌣ x
  commute {A} x y = gradedComm-⌣ 10 10 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (+'-comm 10 10) refl)
    ∙ transportRefl _

private
  module _ {A : Type₀} where
    rotate : (x : coHom 10 A) (y : coHom 5 A) → x ⌣ y ≡ y ⌣ x
    rotate x y = gradedComm-⌣ 10 5 x y
      ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (+'-comm 5 10) refl)
      ∙ transportRefl _

    assoc : (i j k : ℕ) (x : coHom i A) (y : coHom j A) (z : coHom k A) →
      x ⌣ (y ⌣ z) ≡ subst (λ n → coHom n A) (sym (+'-assoc i j k)) ((x ⌣ y) ⌣ z)
    assoc = assoc-⌣

    zero-square : (x y : coHom 5 A) → x ⌣ x ≡ 0ₕ 10 → (x ⌣ y) ⌣ (x ⌣ y) ≡ 0ₕ 20
    zero-square x y p = assoc 10 5 5 (x ⌣ y) x y
      ∙ cong (λ q → subst (λ n → coHom n A) q (((x ⌣ y) ⌣ x) ⌣ y))
        (isSetℕ _ _ (sym (+'-assoc 10 5 5)) refl) ∙ transportRefl _
      ∙ cong (_⌣ y) (rotate (x ⌣ y) x ∙ assoc 5 5 5 x x y
        ∙ cong (λ q → subst (λ n → coHom n A) q ((x ⌣ x) ⌣ y))
          (isSetℕ _ _ (sym (+'-assoc 5 5 5)) refl) ∙ transportRefl _
        ∙ cong (_⌣ y) p ∙ 0ₕ-⌣ 10 5 y)
      ∙ 0ₕ-⌣ 15 5 y

    combine : (x y : coHom 5 A) (z : coHom 10 A) → (x ⌣ y) ⌣ z ≡ x ⌣ (y ⌣ z)
    combine x y z = sym (assoc 5 5 10 x y z
      ∙ cong (λ q → subst (λ n → coHom n A) q ((x ⌣ y) ⌣ z))
        (isSetℕ _ _ (sym (+'-assoc 5 5 10)) refl) ∙ transportRefl _)

  F G : Words → coHomK 20
  F w = quadratic w ⌣ₖ quadratic w
  G w = mulK 2 (quartic w)
  module I = Ind.On (S₊∙ 5) 20 F G

  rep : {A : Type₀} (v : A → Words) → mul 2 ST.∣ (λ t → quartic (v t)) ∣₂ ≡ ST.∣ (λ t → G (v t)) ∣₂
  rep v = represented 20 2 (λ t → quartic (v t))

  cons : {A : Type₀} (x : A → S) (v : A → Words) → I.Law v → I.Law (λ t → x t J.∷ v t)
  cons {A} x v h = rightDistr-⌣ 10 10 ab c (ab +ₕ c)
    ∙ cong₂ _+ₕ_ (leftDistr-⌣ 10 10 ab ab c
      ∙ cong (_+ₕ (ab ⌣ c)) (zero-square a b (cong ST.∣_∣₂ (funExt λ t → sq (x t))))
      ∙ lUnitₕ _ _ ∙ z)
      (leftDistr-⌣ 10 10 c ab c ∙ cong₂ _+ₕ_ (commute c ab ∙ z) (h ∙ sym (rep v)))
    ∙ assocₕ _ ad ad (mul 2 e)
    ∙ cong (_+ₕ mul 2 e) (cong (ad +ₕ_) (sym (rUnitₕ _ ad)))
    ∙ sym (ℤ·isHom (pos 2) (coHomGroup _ A) ad e)
    ∙ rep (λ t → x t J.∷ v t)
    where
    a = ST.∣ (λ t → u (x t)) ∣₂
    b = ST.∣ (λ t → linear (v t)) ∣₂
    c = ST.∣ (λ t → quadratic (v t)) ∣₂
    d = ST.∣ (λ t → cubic (v t)) ∣₂
    e = ST.∣ (λ t → quartic (v t)) ∣₂
    ab = a ⌣ b
    ad = a ⌣ d
    z : ab ⌣ c ≡ ad
    z = combine a b c ∙ cong (λ (z : coHom 15 A) → a ⌣ z) (cong (coHomFun 15 v) mixed)

abstract
  fourth : {A : Type₀} (v : A → Words) →
    ST.∣ (λ t → quadratic (v t)) ∣₂ ⌣ ST.∣ (λ t → quadratic (v t)) ∣₂ ≡
      mul 2 ST.∣ (λ t → quartic (v t)) ∣₂
  fourth v = cong (ST.map (λ f t → f (v t)))
    (I.induction (0ₖ-⌣ₖ 10 10 (0ₖ 10) ∙ sym (lUnitₖ 20 (0ₖ 20 +ₖ 0ₖ 20) ∙ lUnitₖ 20 (0ₖ 20))) cons) ∙ sym (rep v)
