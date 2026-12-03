{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.TrimmedMilnorDigits where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; zero-≤; zero-<suc; suc-≤-suc; ¬-<-zero)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (Σ≡Prop; Σ-syntax)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Algebra.MilnorAdmissibleExponents using (Trimmed; trimmed-prop)
open import HopfInvariantOne.Algebra.ProjectiveMilnorMultiplicity using (digit)

Digits : Type₀
Digits = Σ (List ℕ) Trimmed
at : Digits → ℕ → ℕ
at x j = digit j (x .fst)
private
  tail : ∀ a xs → Trimmed (a ∷ xs) → Trimmed xs
  tail a [] c = tt
  tail a (x ∷ xs) c = c
  occupied : ∀ a xs → Trimmed (a ∷ xs) → Σ[ j ∈ ℕ ] (0 < digit j (a ∷ xs))
  occupied a [] c = 0 , c
  occupied a (b ∷ xs) c = suc (occupied b xs c .fst) , occupied b xs c .snd
  lists : ∀ (xs ys : List ℕ) → Trimmed xs → Trimmed ys → (∀ j → digit j xs ≡ digit j ys) → xs ≡ ys
  lists [] [] a b h = refl
  lists [] (y ∷ ys) a b h = Empty.rec (¬-<-zero (subst (0 <_) (sym (h u)) selected))
    where u = occupied y ys b .fst
          selected = occupied y ys b .snd
  lists (x ∷ xs) [] a b h = Empty.rec (¬-<-zero (subst (0 <_) (h u) selected))
    where u = occupied x xs a .fst
          selected = occupied x xs a .snd
  lists (x ∷ xs) (y ∷ ys) a b h = cong₂ _∷_ (h zero) (lists xs ys (tail x xs a) (tail y ys b) (λ j → h (suc j)))
ext : ∀ x y → (∀ j → at x j ≡ at y j) → x ≡ y
ext (xs , a) (ys , b) h = Σ≡Prop trimmed-prop (lists xs ys a b h)

cons : ℕ → Digits → Digits
cons zero ([] , _) = [] , tt
cons (suc n) ([] , _) = (suc n ∷ []) , zero-<suc
cons n ((x ∷ xs) , c) = (n ∷ x ∷ xs) , c
private
  first : ∀ n x → at (cons n x) 0 ≡ n
  first zero ([] , _) = refl
  first (suc n) ([] , _) = refl
  first zero ((x ∷ xs) , _) = refl
  first (suc n) ((x ∷ xs) , _) = refl
  next : ∀ n x j → at (cons n x) (suc j) ≡ at x j
  next zero ([] , _) j = refl
  next (suc n) ([] , _) j = refl
  next zero ((x ∷ xs) , _) j = refl
  next (suc n) ((x ∷ xs) , _) j = refl

tabulate : ℕ → (ℕ → ℕ) → Digits
tabulate zero f = [] , tt
tabulate (suc n) f = cons (f 0) (tabulate n (λ j → f (suc j)))
reads : ∀ n f → ((j : ℕ) → n ≤ j → f j ≡ 0) → (j : ℕ) → at (tabulate n f) j ≡ f j
reads zero f bound j = sym (bound j zero-≤)
reads (suc n) f bound zero = first _ _
reads (suc n) f bound (suc j) = next _ _ j ∙ reads n (λ i → f (suc i)) (λ i le → bound (suc i) (suc-≤-suc le)) j
