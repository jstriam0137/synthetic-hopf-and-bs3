{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinPower where

-- Evaluate a powered suspension on one spherical test map.
-- Source and target charts can have unrelated orientations.
open import Cubical.Foundations.Prelude hiding (comp)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; ·-comm; ·-assoc)
open import Cubical.Data.Int using (pos; abs; abs·)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp; Susp∙; merid; north; south; suspFun; suspFunComp; congSuspEquiv)
open import StemSeven.JamesJoin using (Suspⁿ; up)
open import CrossPower using (Loops; induced; natural; bottom)
open import LineRead using (raw; raw-degree)
open import JoinDegree using (degree; degreeComp; degreeComp'; degreeSusp)

private
  variable X Y Z : Type₀

up-equiv : (m : ℕ) → X ≃ Y → Suspⁿ m X ≃ Suspⁿ m Y
up-equiv zero a = a
up-equiv (suc m) a = congSuspEquiv (up-equiv m a)

stabilize : (Susp X → Loops Y) → Suspⁿ 8 X → Suspⁿ 8 Y
stabilize {Y = Y} v = up 6 (raw (Susp∙ (Susp Y)) v)

module _ where
  weight : (n : ℕ) → (S₊ n → S₊ n) → ℕ
  weight n g = abs (degree n g)

  abstract
    factors : (n : ℕ) (g : X → Y) (a : S₊ n ≃ X) (b : Y ≃ S₊ n)
      (p : S₊ n → X) (q : Y → S₊ n) →
      Σ[ k ∈ ℕ ] k · weight n (fst b ∘ g ∘ fst a) ≡ weight n (q ∘ g ∘ p)
    factors n g a b p q = weight n s · weight n t ,
      sym (·-assoc (weight n s) (weight n t) (weight n f))
      ∙ cong (_·_ (weight n s))
        (sym (abs· (degree n t) (degree n f)) ∙ cong abs (sym (degreeComp' n f t)))
      ∙ sym (abs· (degree n s) (degree n (f ∘ t)))
      ∙ cong abs (sym (degreeComp n s (f ∘ t)))
      ∙ cong (weight n) (funExt λ x → cong q
        (retEq b (g (fst a (t x))) ∙ cong g (secEq a (p x))))
      where
      f s t : S₊ n → S₊ n
      f = fst b ∘ g ∘ fst a
      s = q ∘ invEq b
      t = invEq a ∘ p

    comp : (m : ℕ) (g : Y → Z) (f : X → Y) → up m g ∘ up m f ≡ up m (g ∘ f)
    comp zero g f = refl
    comp (suc m) g f = sym (suspFunComp (up m g) (up m f)) ∙ cong suspFun (comp m g f)

    step : (n : ℕ) (g : S₊ (suc n) → S₊ (suc n)) →
      weight (suc (suc n)) (suspFun g) ≡ weight (suc n) g
    step n g = cong abs (sym (degreeSusp (suc n) g))

    stable : (g : S₊ 9 → S₊ 9) → weight 15 (up 6 g) ≡ weight 9 g
    stable g = step 13 (up 5 g) ∙ step 12 (up 4 g) ∙ step 11 (up 3 g)
      ∙ step 10 (up 2 g) ∙ step 9 (up 1 g) ∙ step 8 g

    on-test : (n : ℕ) (f : X → Y) (p : S₊ 7 → X) (q : Y → S₊ 7) →
      up 2 q ∘ raw (Susp∙ (Susp Y)) (induced n f) ∘ up 2 p
        ≡ raw (S₊∙ 9) (induced n (q ∘ f ∘ p))
    on-test n f p q = funExt λ { north → refl ; south → refl ; (merid x i) j → path x j i }
      where
      path : (x : S₊ 8) → cong (up 2 q) (induced n f (suspFun p x)) ≡
        induced n (q ∘ f ∘ p) x
      path x = natural n q (suspFun f (suspFun p x))
        ∙ cong (bottom n) (funExt⁻ (comp 1 q f) (suspFun p x)
          ∙ funExt⁻ (comp 1 (q ∘ f) p) x)

    read : (n : ℕ) (f : S₊ 7 → S₊ 7) → weight 7 f ≡ 2 →
      weight 9 (raw (S₊∙ 9) (induced n f)) ≡ 2 · n
    read n f h = cong abs (raw-degree 7 n (suspFun f))
      ∙ abs· (pos n) (degree 8 (suspFun f))
      ∙ cong (n ·_) (cong abs (sym (degreeSusp 7 f)) ∙ h)
      ∙ ·-comm n 2

abstract
  scale : (n : ℕ) (f : X → Y) (p : S₊ 7 → X) (q : Y → S₊ 7) →
    abs (degree 7 (q ∘ f ∘ p)) ≡ 2 →
    (a : S₊ 15 ≃ Suspⁿ 8 X) (b : Suspⁿ 8 Y ≃ S₊ 15) →
    Σ[ k ∈ ℕ ] k · abs (degree 15 (fst b ∘ stabilize (induced n f) ∘ fst a)) ≡ 2 · n
  scale {Y = Y} n f p q h a b = let
    g = raw (Susp∙ (Susp Y)) (induced n f)
    k , r = factors 15 (up 6 g) a b (up 8 p) (up 8 q)
    in k , r ∙ cong (weight 15)
      (cong (up 8 q ∘_) (comp 6 g (up 2 p))
        ∙ comp 6 (up 2 q) (g ∘ up 2 p) ∙ cong (up 6) (on-test n f p q))
      ∙ stable (raw (S₊∙ 9) (induced n (q ∘ f ∘ p))) ∙ read n (q ∘ f ∘ p) h
