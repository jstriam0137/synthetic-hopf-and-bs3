{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthWordPower where

-- The first four divided powers on J(S⁴).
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

open import EvenWordSquare using (module Four; commute₄)
open Four using (W; S; u; linear; quadratic)
open Four.Even commute₄ using (square)
-- Adjoining a letter gives the recursion for every subsequent power.
next : (n : ℕ) → (W → coHomK n) → W → coHomK (4 +' n)
next n f J.[] = 0ₖ _
next n f (x J.∷ w) = (u x ⌣ₖ f w) +ₖ next n f w
next n f (J.unit w i) = (sym (lUnitₖ _ (next n f w)) ∙ cong (_+ₖ next n f w)
  (sym (0ₖ-⌣ₖ 4 n (f w)))) i

cubic : W → coHomK 12
cubic = next 8 quadratic

quartic : W → coHomK 16
quartic = next 12 cubic

private
  sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 8
  sq north = refl
  sq south = refl
  sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 4} {m = 4})
    (cong u (merid a)) (cong u (merid a))
    ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
    ∙ (λ t j → ⌣ₖ-0ₖ 4 4 (u (merid a j)) t)) k i

  vanish : (n k : ℕ) → mulK k (0ₖ n) ≡ 0ₖ n
  vanish n zero = refl
  vanish n (suc k) = lUnitₖ n _ ∙ vanish n k

  module _ {A : Type₀} where
    assoc : (l : ℕ) (x y : coHom 4 A) (z : coHom (suc l) A) →
      x ⌣ (y ⌣ z) ≡ (x ⌣ y) ⌣ z
    assoc l x y z = assoc-⌣ 4 4 (suc l) x y z
      ∙ cong (λ p → subst (λ k → coHom k A) p ((x ⌣ y) ⌣ z))
        (isSetℕ _ _ (sym (+'-assoc 4 4 (suc l))) refl) ∙ transportRefl _

    -- The two occurrences of the new letter cannot both contribute.
    expand : (l k : ℕ) (a b : coHom 4 A) (c : coHom (suc l) A)
      (d : coHom (4 +' (suc l)) A) (e : coHom (4 +' (4 +' (suc l))) A) →
      a ⌣ a ≡ 0ₕ 8 → b ⌣ c ≡ mul k d → b ⌣ d ≡ mul (suc k) e →
      (a +ₕ b) ⌣ ((a ⌣ c) +ₕ d) ≡ mul (suc k) ((a ⌣ d) +ₕ e)
    expand l k a b c d e aa bc bd =
      rightDistr-⌣ 4 _ a b _
      ∙ cong₂ _+ₕ_ (leftDistr-⌣ 4 _ a _ _
        ∙ cong (_+ₕ t) (assoc l a a c ∙ cong (_⌣ c) aa ∙ 0ₕ-⌣ 8 _ c) ∙ lUnitₕ _ t)
        (leftDistr-⌣ 4 _ b _ _ ∙ cong₂ _+ₕ_
          (assoc l b a c ∙ cong (_⌣ c) (commute₄ b a) ∙ sym (assoc l a b c)
            ∙ cong (a ⌣_) bc ∙ right 4 _ k a d) bd)
      ∙ assocₕ _ t (mul k t) (mul (suc k) e)
      ∙ sym (ℤ·isHom (pos (suc k)) (coHomGroup _ A) t e)
      where
      t = a ⌣ d

Power : (n : ℕ) → ℕ → (W → coHomK n) → (W → coHomK (4 +' n)) → Type₁
Power n k f g = {A : Type₀} (v : A → W) →
  ST.∣ (λ t → linear (v t)) ∣₂ ⌣ ST.∣ (λ t → f (v t)) ∣₂ ≡
  mul k ST.∣ (λ t → g (v t)) ∣₂

private
  module Prove (n k : ℕ) (f : W → coHomK n) (g : W → coHomK (4 +' n)) where
    F : W → coHomK (4 +' n)
    F w = linear w ⌣ₖ f w
    G : W → coHomK (4 +' n)
    G w = mulK k (g w)
    module I = Ind.On (S₊∙ 4) (4 +' n) F G
    Law : {A : Type₀} → (A → W) → Type₀
    Law v = ST.∣ (λ t → linear (v t)) ∣₂ ⌣ ST.∣ (λ t → f (v t)) ∣₂ ≡
      mul k ST.∣ (λ t → g (v t)) ∣₂

    all : g J.[] ≡ 0ₖ (4 +' n) →
      ({A : Type₀} (x : A → S) (v : A → W) → Law v → Law (λ t → x t J.∷ v t)) →
      Power n k f g
    all base step {A} v = cong (ST.map (λ h a → h (v a))) (I.induction nil-law go) ∙ sym (rep v)
      where
      nil-law : F J.[] ≡ G J.[]
      nil-law = 0ₖ-⌣ₖ 4 n (f J.[]) ∙ sym (cong (mulK k) base ∙ vanish _ k)
      rep : {B : Type₀} (w : B → W) →
        mul k ST.∣ (λ t → g (w t)) ∣₂ ≡ ST.∣ (λ t → G (w t)) ∣₂
      rep w = represented _ k (λ t → g (w t))
      go : {B : Type₀} (x : B → S) (w : B → W) → I.Law w → I.Law (λ t → x t J.∷ w t)
      go x w h = step x w (h ∙ sym (rep w)) ∙ rep (λ t → x t J.∷ w t)

abstract
  third : Power 8 3 quadratic cubic
  third = Prove.all 8 3 quadratic cubic refl λ x v →
    expand 3 2 ST.∣ (λ t → u (x t)) ∣₂ _ _ _ _
      (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (square v)

  fourth : Power 12 4 cubic quartic
  fourth = Prove.all 12 4 cubic quartic refl λ x v →
    expand 7 3 ST.∣ (λ t → u (x t)) ∣₂ _ _ _ _
      (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (third v)
