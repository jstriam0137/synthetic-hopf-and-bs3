{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesTripleProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; module PlusBis)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
open import Cubical.HITs.Truncation using (∣_∣ₕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Base as J
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import StemSeven.JamesPowers using (mul; mulK; represented; right)
import StemSeven.JamesInduction as Ind
open PlusBis

import JamesWordClasses as Classes
import SevenWordPowers as P

-- Prefixing a letter a sends D₁ to a + D₁, D₂ to aD₁ + D₂
-- and D₃ to aD₂ + D₃. Thus D₁D₂ = 3D₃ in even dimension
-- and D₁D₂ = D₃ in odd dimension, where D₁² vanishes.
module At (k : ℕ) where
  open Classes.At k using (Words; linear; quadratic; cubic)
  d = 2 Cubical.Data.Nat.+ k
  m = d +' d
  n = d +' m
  S = S₊ d
  u : S → coHomK d
  u = ∣_∣ₕ
  private
    sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ m
    sq north = refl
    sq south = refl
    sq (merid a i) j = (cong₂Funct (_⌣ₖ_ {n = d} {m = d})
      (cong u (merid a)) (cong u (merid a))
      ∙ sym (rUnit (λ t → u (merid a t) ⌣ₖ u north))
      ∙ (λ t j → ⌣ₖ-0ₖ d d (u (merid a j)) t)) j i

    module _ {A : Type₀} where
      zero-class : (p q : ℕ) (e : p ≡ q) → subst (λ i → coHom i A) e (0ₕ p) ≡ 0ₕ q
      zero-class p q e = fromPathP (λ i → 0ₕ (e i))
      move : (x y z : coHom d A) → x ⌣ (y ⌣ z) ≡
        subst (λ i → coHom i A) (sym (+'-assoc d d d)) ((x ⌣ y) ⌣ z)
      move = assoc-⌣ d d d
      erase : (x y : coHom d A) → x ⌣ x ≡ 0ₕ m → x ⌣ (x ⌣ y) ≡ 0ₕ n
      erase x y a = move x x y ∙ cong (subst (λ i → coHom i A) (sym (+'-assoc d d d)))
        (cong (_⌣ y) a ∙ 0ₕ-⌣ m d y) ∙ zero-class _ _ (sym (+'-assoc d d d))
      switch : (x y : coHom d A) → y ⌣ x ≡ x ⌣ y → y ⌣ (x ⌣ y) ≡ x ⌣ (y ⌣ y)
      switch x y a = move y x y ∙ cong (subst (λ i → coHom i A) (sym (+'-assoc d d d)))
        (cong (_⌣ y) a) ∙ sym (move x y y)

    F G : Words → coHomK n
    F w = linear w ⌣ₖ quadratic w
    G w = mulK 3 (cubic w)
    module I = Ind.On (S₊∙ d) n F G
    rep : {A : Type₀} (v : A → Words) → mul 3 ST.∣ (λ t → cubic (v t)) ∣₂ ≡ ST.∣ (λ t → G (v t)) ∣₂
    rep v = represented n 3 (λ t → cubic (v t))

  module Even (swap : {A : Type₀} (x y : coHom d A) → x ⌣ y ≡ y ⌣ x) where
    private
      cons : {A : Type₀} (x : A → S) (v : A → Words) → I.Law v → I.Law (λ t → x t J.∷ v t)
      cons {A} x v h = rightDistr-⌣ d m a b (ab +ₕ c)
        ∙ cong₂ _+ₕ_ (leftDistr-⌣ d m a ab c
          ∙ cong (_+ₕ ac) (erase a b (cong ST.∣_∣₂ (funExt λ t → sq (x t)))) ∙ lUnitₕ n ac)
          (leftDistr-⌣ d m b ab c ∙ cong₂ _+ₕ_
            (switch a b (swap b a) ∙ cong (a ⌣_) (P.Square.Even.twice k swap v) ∙ right d m 2 a c)
            (h ∙ sym (rep v)))
        ∙ assocₕ n ac (mul 2 ac) (mul 3 z)
        ∙ sym (ℤ·isHom (pos 3) (coHomGroup n A) ac z)
        ∙ rep (λ t → x t J.∷ v t)
        where
        a = ST.∣ (λ t → u (x t)) ∣₂
        b = ST.∣ (λ t → linear (v t)) ∣₂
        c = ST.∣ (λ t → quadratic (v t)) ∣₂
        z = ST.∣ (λ t → cubic (v t)) ∣₂
        ab = a ⌣ b
        ac = a ⌣ c
      base : F J.[] ≡ G J.[]
      base = 0ₖ-⌣ₖ d m (0ₖ m) ∙ sym (lUnitₖ n _ ∙ lUnitₖ n _ ∙ lUnitₖ n _)
    abstract
      third : {A : Type₀} (v : A → Words) →
        ST.∣ (λ t → linear (v t)) ∣₂ ⌣ ST.∣ (λ t → quadratic (v t)) ∣₂ ≡
          mul 3 ST.∣ (λ t → cubic (v t)) ∣₂
      third v = cong (ST.map (λ f t → f (v t))) (I.induction base cons) ∙ sym (rep v)

  module Odd (swap : {A : Type₀} (x y : coHom d A) → x ⌣ y ≡ -ₕ (y ⌣ x)) where
    private
      module Q = Ind.On (S₊∙ d) m (λ w → linear w ⌣ₖ linear w) (λ _ → 0ₖ m)
      module T = Ind.On (S₊∙ d) n F cubic
      cons₂ : {A : Type₀} (x : A → S) (v : A → Words) → Q.Law v → Q.Law (λ t → x t J.∷ v t)
      cons₂ x v h = rightDistr-⌣ d d a b (a +ₕ b)
        ∙ cong₂ _+ₕ_ (leftDistr-⌣ d d a a b ∙ cong (_+ₕ (a ⌣ b))
          (cong ST.∣_∣₂ (funExt λ t → sq (x t))) ∙ lUnitₕ m (a ⌣ b))
          (leftDistr-⌣ d d b a b ∙ cong₂ _+ₕ_ (swap b a) h ∙ rUnitₕ m (-ₕ (a ⌣ b)))
        ∙ rCancelₕ m (a ⌣ b)
        where
        a = ST.∣ (λ t → u (x t)) ∣₂
        b = ST.∣ (λ t → linear (v t)) ∣₂

    abstract
      square : ST.∣ (λ w → linear w ⌣ₖ linear w) ∣₂ ≡ 0ₕ m
      square = Q.induction (0ₖ-⌣ₖ d d (0ₖ d)) cons₂

    private
      cons₃ : {A : Type₀} (x : A → S) (v : A → Words) → T.Law v → T.Law (λ t → x t J.∷ v t)
      cons₃ {A} x v h = rightDistr-⌣ d m a b (ab +ₕ c)
        ∙ cong₂ _+ₕ_ (leftDistr-⌣ d m a ab c
          ∙ cong (_+ₕ ac) (erase a b (cong ST.∣_∣₂ (funExt λ t → sq (x t)))) ∙ lUnitₕ n ac)
          (leftDistr-⌣ d m b ab c ∙ cong₂ _+ₕ_ twice h ∙ lUnitₕ n ST.∣ (λ t → cubic (v t)) ∣₂)
        where
        a = ST.∣ (λ t → u (x t)) ∣₂
        b = ST.∣ (λ t → linear (v t)) ∣₂
        c = ST.∣ (λ t → quadratic (v t)) ∣₂
        ab = a ⌣ b
        ac = a ⌣ c
        twice : b ⌣ ab ≡ 0ₕ n
        twice = cong (b ⌣_) (swap a b) ∙ sym (-ₕDistᵣ d m b (b ⌣ a))
          ∙ cong -ₕ_ (erase b a (cong (ST.map (λ f t → f (v t))) square))
          ∙ sym (rUnitₕ n (-ₕ (0ₕ n))) ∙ lCancelₕ n (0ₕ n)

    abstract
      third : ST.∣ F ∣₂ ≡ ST.∣ cubic ∣₂
      third = T.induction (0ₖ-⌣ₖ d m (0ₖ m)) cons₃
