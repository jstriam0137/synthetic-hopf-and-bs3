{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvenWordSquare where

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
open PlusBis

module Words (k : ℕ) where
  d = suc (suc k)
  S = S₊ d
  W = J.James (S₊∙ d)
  u : S → coHomK d
  u = ∣_∣ₕ

  linear : W → coHomK d
  linear J.[] = 0ₖ d
  linear (x J.∷ w) = u x +ₖ linear w
  linear (J.unit w i) = lUnitₖ d (linear w) (~ i)

  quadratic : W → coHomK (d +' d)
  quadratic J.[] = 0ₖ _
  quadratic (x J.∷ w) = (u x ⌣ₖ linear w) +ₖ quadratic w
  quadratic (J.unit w i) = (sym (lUnitₖ _ (quadratic w)) ∙ cong (_+ₖ quadratic w)
    (sym (0ₖ-⌣ₖ d d (linear w)))) i

  private
    sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ (d +' d)
    sq north = refl
    sq south = refl
    sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = d} {m = d})
      (cong u (merid a)) (cong u (merid a))
      ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
      ∙ (λ t j → ⌣ₖ-0ₖ d d (u (merid a j)) t)) k i

    vanish : (n k : ℕ) → mulK k (0ₖ n) ≡ 0ₖ n
    vanish n zero = refl
    vanish n (suc k) = lUnitₖ n _ ∙ vanish n k

  module Even (swap : {A : Type₀} (x y : coHom d A) → x ⌣ y ≡ y ⌣ x) where
    Power : (n : ℕ) → ℕ → (W → coHomK n) → (W → coHomK (d +' n)) → Type₁
    Power n k f g = {A : Type₀} (v : A → W) →
      ST.∣ (λ t → linear (v t)) ∣₂ ⌣ ST.∣ (λ t → f (v t)) ∣₂ ≡
      mul k ST.∣ (λ t → g (v t)) ∣₂

    private
      module Prove (n k : ℕ) (f : W → coHomK n) (g : W → coHomK (d +' n)) where
        F : W → coHomK (d +' n)
        F w = linear w ⌣ₖ f w
        G : W → coHomK (d +' n)
        G w = mulK k (g w)
        module I = Ind.On (S₊∙ d) (d +' n) F G
        Law : {A : Type₀} → (A → W) → Type₀
        Law v = ST.∣ (λ t → linear (v t)) ∣₂ ⌣ ST.∣ (λ t → f (v t)) ∣₂ ≡
          mul k ST.∣ (λ t → g (v t)) ∣₂

        all : g J.[] ≡ 0ₖ (d +' n) →
          ({A : Type₀} (x : A → S) (v : A → W) → Law v → Law (λ t → x t J.∷ v t)) →
          Power n k f g
        all base step {A} v = cong (ST.map (λ h a → h (v a))) (I.induction nil-law go) ∙ sym (rep v)
          where
          nil-law : F J.[] ≡ G J.[]
          nil-law = 0ₖ-⌣ₖ d n (f J.[]) ∙ sym (cong (mulK k) base ∙ vanish _ k)
          rep : {B : Type₀} (w : B → W) →
            mul k ST.∣ (λ t → g (w t)) ∣₂ ≡ ST.∣ (λ t → G (w t)) ∣₂
          rep w = represented _ k (λ t → g (w t))
          go : {B : Type₀} (x : B → S) (w : B → W) → I.Law w → I.Law (λ t → x t J.∷ w t)
          go x w h = step x w (h ∙ sym (rep w)) ∙ rep (λ t → x t J.∷ w t)

      module Square = Prove d 2 linear quadratic

      cons : {A : Type₀} (x : A → S) (v : A → W) → Square.Law v →
        Square.Law (λ t → x t J.∷ v t)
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

    abstract
      square : Power d 2 linear quadratic
      square = Square.all refl cons

module Four = Words 2
module Eight = Words 6

abstract
  commute₄ : {A : Type₀} (x y : coHom 4 A) → x ⌣ y ≡ y ⌣ x
  commute₄ {A} x y = gradedComm-⌣ 4 4 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (+'-comm 4 4) refl)
    ∙ transportRefl _

  commute₈ : {A : Type₀} (x y : coHom 8 A) → x ⌣ y ≡ y ⌣ x
  commute₈ {A} x y = gradedComm-⌣ 8 8 x y
    ∙ cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (+'-comm 8 8) refl)
    ∙ transportRefl _
