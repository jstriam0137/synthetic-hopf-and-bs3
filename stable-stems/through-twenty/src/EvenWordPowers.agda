{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EvenWordPowers where

-- Integral divided powers of arbitrary length on the James space
-- of an even sphere. Index zero denotes the first power.
-- Keep the lengths symbolic, including in the associativity law.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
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

import EvenWordSquare

module For (l : ℕ) where
  module Q = EvenWordSquare.Words l
  open Q public using (d; S; W; u; linear; quadratic)

  next : (n : ℕ) → (W → coHomK n) → W → coHomK (d +' n)
  next n f J.[] = 0ₖ _
  next n f (x J.∷ w) = (u x ⌣ₖ f w) +ₖ next n f w
  next n f (J.unit w i) = (sym (lUnitₖ _ (next n f w)) ∙ cong (_+ₖ next n f w)
    (sym (0ₖ-⌣ₖ d n (f w)))) i

  degree : ℕ → ℕ
  degree zero = d
  degree (suc r) = d +' degree r

  power : (r : ℕ) → W → coHomK (degree r)
  power zero = linear
  power (suc zero) = quadratic
  power (suc (suc r)) = next (degree (suc r)) (power (suc r))

  prefix : (r : ℕ) (x : S) (w : W) →
    power (suc r) (x J.∷ w) ≡ (u x ⌣ₖ power r w) +ₖ power (suc r) w
  prefix zero x w = refl
  prefix (suc r) x w = refl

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

      module _ {A : Type₀} where
        zero-path : {i j : ℕ} (p : i ≡ j) →
          subst (λ n → coHom n A) p (0ₕ i) ≡ 0ₕ j
        zero-path {i} p = J (λ j q → subst (λ n → coHom n A) q (0ₕ i) ≡ 0ₕ j)
          (transportRefl _) p

        expand : (n k : ℕ) (a b : coHom d A) (c : coHom n A)
          (w : coHom (d +' n) A) (e : coHom (d +' (d +' n)) A) →
          a ⌣ a ≡ 0ₕ (d +' d) → b ⌣ c ≡ mul k w → b ⌣ w ≡ mul (suc k) e →
          (a +ₕ b) ⌣ ((a ⌣ c) +ₕ w) ≡ mul (suc k) ((a ⌣ w) +ₕ e)
        expand n k a b c w e aa bc bw =
          rightDistr-⌣ d _ a b _
          ∙ cong₂ _+ₕ_ (leftDistr-⌣ d _ a _ _
            ∙ cong (_+ₕ t) (assoc-⌣ d d n a a c
              ∙ cong cast (cong (_⌣ c) aa ∙ 0ₕ-⌣ (d +' d) n c)
              ∙ zero-path (sym (+'-assoc d d n))) ∙ lUnitₕ _ t)
            (leftDistr-⌣ d _ b _ _ ∙ cong₂ _+ₕ_
              (assoc-⌣ d d n b a c ∙ cong cast (cong (_⌣ c) (swap b a))
                ∙ sym (assoc-⌣ d d n a b c) ∙ cong (a ⌣_) bc ∙ right d _ k a w) bw)
          ∙ assocₕ _ t (mul k t) (mul (suc k) e)
          ∙ sym (ℤ·isHom (pos (suc k)) (coHomGroup _ A) t e)
          where
          cast = subst (λ n → coHom n A) (sym (+'-assoc d d n))
          t = a ⌣ w

    abstract
      divided : (r : ℕ) → Power (degree r) (2 + r) (power r) (power (suc r))
      divided zero = Q.Even.square swap
      divided (suc r) = Prove.all (degree (suc r)) (3 + r) (power (suc r))
        (power (suc (suc r))) refl λ x v h →
          cong (ST.∣ (λ t → linear (x t J.∷ v t)) ∣₂ ⌣_)
            (cong ST.∣_∣₂ (funExt λ t → prefix r (x t) (v t)))
          ∙ expand (degree r) (2 + r) ST.∣ (λ t → u (x t)) ∣₂ _ _ _ _
            (cong ST.∣_∣₂ (funExt λ t → sq (x t))) (divided r v) h
