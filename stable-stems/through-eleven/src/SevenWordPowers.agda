{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenWordPowers where

-- The first divided square for words on even-dimensional spheres.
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
open import StemSeven.JamesPowers using (mul; mulK; represented)
import StemSeven.JamesInduction as Ind
open import Cubical.Foundations.Function using (_∘_)
import JamesWordClasses as Classes
import SixLetterProduct
open PlusBis

-- Formulas on the common word coordinates, natural under pullback.
private
  module W = Classes.At 4

abstract
  third : {A : Type₀} (v : A → W.Words) →
    ST.∣ W.linear ∘ v ∣₂ ⌣ ST.∣ W.quadratic ∘ v ∣₂ ≡ mul 3 ST.∣ W.cubic ∘ v ∣₂
  third {A} v = cong (ST.map (_∘ v)) SixLetterProduct.mixed
    ∙ cong (c +ₕ_) (cong (c +ₕ_) (sym (rUnitₕ 18 c)))
    where
    c : coHom 18 A
    c = ST.∣ W.cubic ∘ v ∣₂

module Square (k : ℕ) where
  open Classes.At k using (Words; linear; quadratic)
  d = suc (suc k)
  S = S₊ d
  u : S → coHomK d
  u = ∣_∣ₕ

  Law : {A : Type₀} (v : A → Words) → Type₀
  Law v = ST.∣ linear ∘ v ∣₂ ⌣ ST.∣ linear ∘ v ∣₂ ≡ mul 2 ST.∣ quadratic ∘ v ∣₂

  private
    sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ (d +' d)
    sq north = refl
    sq south = refl
    sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = d} {m = d})
      (cong u (merid a)) (cong u (merid a))
      ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
      ∙ (λ t j → ⌣ₖ-0ₖ d d (u (merid a j)) t)) k i

    module I = Ind.On (S₊∙ d) (d +' d) (λ w → linear w ⌣ₖ linear w)
      (mulK 2 ∘ quadratic)
    rep : {A : Type₀} (v : A → Words) →
      mul 2 ST.∣ quadratic ∘ v ∣₂ ≡ ST.∣ mulK 2 ∘ quadratic ∘ v ∣₂
    rep v = represented _ 2 (quadratic ∘ v)

  module Even (swap : {A : Type₀} (x y : coHom d A) → x ⌣ y ≡ y ⌣ x) where
    private
      cons : {A : Type₀} (x : A → S) (v : A → Words) → Law v →
        Law (λ t → x t J.∷ v t)
      cons {A} x v law = rightDistr-⌣ d d a b (a +ₕ b)
        ∙ cong₂ _+ₕ_ (leftDistr-⌣ d d a a b
          ∙ cong (_+ₕ ab) (cong ST.∣_∣₂ (funExt λ t → sq (x t))) ∙ lUnitₕ _ ab)
          (leftDistr-⌣ d d b a b ∙ cong₂ _+ₕ_ (swap b a) law)
        ∙ assocₕ _ ab ab (mul 2 c)
        ∙ cong (_+ₕ mul 2 c) (cong (ab +ₕ_) (sym (rUnitₕ _ ab)))
        ∙ sym (ℤ·isHom (pos 2) (coHomGroup _ A) ab c)
        where
        a = ST.∣ (λ t → u (x t)) ∣₂
        b = ST.∣ (λ t → linear (v t)) ∣₂
        c = ST.∣ (λ t → quadratic (v t)) ∣₂
        ab = a ⌣ b

      step : {A : Type₀} (x : A → S) (v : A → Words) → I.Law v →
        I.Law (λ t → x t J.∷ v t)
      step x v p = cons x v (p ∙ sym (rep v)) ∙ rep (λ t → x t J.∷ v t)

    abstract
      twice : {A : Type₀} (v : A → Words) → Law v
      twice v = cong (ST.map (_∘ v)) (I.induction refl step) ∙ sym (rep v)

private
  commute₈ : {A : Type₀} (x y : coHom 8 A) → x ⌣ y ≡ y ⌣ x
  commute₈ {A} x y = gradedComm-⌣ 8 8 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (+'-comm 8 8) refl)
    ∙ transportRefl _

square₈ : {A : Type₀} (v : A → Classes.At.Words 6) → Square.Law 6 v
square₈ = Square.Even.twice 6 commute₈

private
  commute₁₀ : {A : Type₀} (x y : coHom 10 A) → x ⌣ y ≡ y ⌣ x
  commute₁₀ {A} x y = gradedComm-⌣ 10 10 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (+'-comm 10 10) refl)
    ∙ transportRefl _

square₁₀ : {A : Type₀} (v : A → Classes.At.Words 8) → Square.Law 8 v
square₁₀ = Square.Even.twice 8 commute₁₀

private
  commute₁₂ : {A : Type₀} (x y : coHom 12 A) → x ⌣ y ≡ y ⌣ x
  commute₁₂ {A} x y = gradedComm-⌣ 12 12 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (+'-comm 12 12) refl)
    ∙ transportRefl _

square₁₂ : {A : Type₀} (v : A → Classes.At.Words 10) → Square.Law 10 v
square₁₂ = Square.Even.twice 10 commute₁₂
