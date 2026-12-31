{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthWordPower where

-- The leading-letter recurrence takes D₁Dₖ = (k + 1)Dₖ₊₁ to the next coefficient on J(S⁴).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; isSetℕ; module PlusBis)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import StemSeven.JamesPowers using (mul; mulK; represented; right)
import StemSeven.JamesInduction as Ind
open PlusBis

open import EvenWordSquare using (module Four; commute₄)
open Four using (W; S; u; linear; quadratic)
open Four.Even commute₄ using (square)
open import FourthWordPower using (Power; next; cubic; quartic; fourth)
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
  advance : (l k : ℕ) (f : W → coHomK (suc l))
    → Power (suc l) k f (next (suc l) f)
    → Power (4 +' suc l) (suc k) (next (suc l) f) (next (4 +' suc l) (next (suc l) f))
  advance l k f prev = Prove.all (4 +' suc l) (suc k) (next (suc l) f)
    (next (4 +' suc l) (next (suc l) f)) refl λ x v →
    expand l k ST.∣ (λ t → u (x t)) ∣₂ ST.∣ (λ t → linear (v t)) ∣₂
      ST.∣ (λ t → f (v t)) ∣₂ ST.∣ (λ t → next (suc l) f (v t)) ∣₂
      ST.∣ (λ t → next (4 +' suc l) (next (suc l) f) (v t)) ∣₂
      (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (prev v)

quintic : W → coHomK 20
quintic = next 16 quartic

abstract
  fifth : Power 16 5 quartic quintic
  fifth = advance 11 4 cubic fourth
