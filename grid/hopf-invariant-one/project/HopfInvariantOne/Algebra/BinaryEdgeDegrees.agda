{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.BinaryEdgeDegrees where

-- A binary edge is determined by its internal degree, since the odd
-- part is 2^(length)-1 and the starting vertex is the 2-adic valuation.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_; doubleℕ)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Sigma using (_×_)
import HopfInvariantOne.Algebra.LucasParity as L
open import HopfInvariantOne.Algebra.BooleanReflection using (odd; half)
open import HopfInvariantOne.Algebra.MayBinaryWeight using (double-as-add)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
open import HopfInvariantOne.Algebra.MilnorInternalGrading using (xiDegree)
edgeDegree : ℕ × ℕ → ℕ
edgeDegree (j , t) = xiDegree (suc j) · twoPower t

private
  cancel-double : (a b : ℕ) → a + a ≡ b + b → a ≡ b
  cancel-double a b p = sym (L.half-double a)
    ∙ cong half (double-as-add a ∙ p ∙ sym (double-as-add b)) ∙ L.half-double b

  even-not-odd : (a b : ℕ) → a + a ≡ suc (b + b) → ⊥
  even-not-odd a b p = false≢true (sym (L.odd-double a)
    ∙ cong odd (double-as-add a ∙ p ∙ cong suc (sym (double-as-add b))) ∙ L.odd-odd-double b)

  xi-injective : (a b : ℕ) → xiDegree a ≡ xiDegree b → a ≡ b
  xi-injective zero zero p = refl
  xi-injective zero (suc b) p = Empty.rec (Nat.znots p)
  xi-injective (suc a) zero p = Empty.rec (Nat.snotz p)
  xi-injective (suc a) (suc b) p = cong suc (xi-injective a b (cancel-double (xiDegree a) (xiDegree b) (Nat.injSuc p)))

  base : (j : ℕ) → edgeDegree (j , 0) ≡ suc (xiDegree j + xiDegree j)
  base j = Nat.·-identityʳ _
  step : (j t : ℕ) → edgeDegree (j , suc t) ≡ edgeDegree (j , t) + edgeDegree (j , t)
  step j t = sym (Nat.·-distribˡ _ _ _)

degree-injective : (j t k u : ℕ) → edgeDegree (j , t) ≡ edgeDegree (k , u) → (j ≡ k) × (t ≡ u)
degree-injective j zero k zero p = Nat.injSuc (xi-injective (suc j) (suc k) (sym (base j) ∙ p ∙ base k)) , refl
degree-injective j zero k (suc u) p = Empty.rec (even-not-odd _ _ (sym (step k u) ∙ sym p ∙ base j))
degree-injective j (suc t) k zero p = Empty.rec (even-not-odd _ _ (sym (step j t) ∙ p ∙ base k))
degree-injective j (suc t) k (suc u) p = a .fst , cong suc (a .snd)
  where a = degree-injective j t k u (cancel-double _ _ (sym (step j t) ∙ p ∙ step k u))

power-edge : (m : ℕ) → edgeDegree (0 , m) ≡ twoPower m
power-edge m = Nat.·-identityˡ _

only-power-edge : (j t m : ℕ) → edgeDegree (j , t) ≡ twoPower m → (j , t) ≡ (0 , m)
only-power-edge j t m p = cong₂ _,_ (coords .fst) (coords .snd)
  where
  coords = degree-injective j t 0 m (p ∙ sym (power-edge m))

