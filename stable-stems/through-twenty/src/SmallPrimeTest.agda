{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SmallPrimeTest where

-- Peeling small prime factors from a positive annihilator.
-- Using an inverse on the remaining cyclic group avoids a
-- factorization of the annihilator, or any decision about elements.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_; _+_; +-suc; +-comm; ·-comm; ·-distribʳ; ·-distribˡ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-suc; suc-≤-suc; pred-≤-pred; ≤-refl; ≤-trans; ¬-<-zero)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.TorsionTransfer using (Inverse; inverse)
open import StemThree.TwoPrimaryReadout using (multiply)

module Arithmetic where
  Case : (r n : ℕ) → Type
  Case r n = (Σ[ k ∈ ℕ ] (suc k ≤ n) × (suc n ≡ suc k · r))
    ⊎ (Σ[ i ∈ ℕ ] Σ[ j ∈ ℕ ] i · r ≡ suc (j · suc n))

  result : (r n : ℕ) → Case r n →
    (Σ[ k ∈ ℕ ] (suc k ≤ n) × (suc n ≡ suc k · r)) ⊎ Inverse (suc n) r
  result r n (inl x) = inl x
  result r n (inr (i , j , p)) = inr (inverse (suc n) r i j p)

  step : (a n : ℕ) → Case (suc a) n → Case (suc a) (suc a + n)
  step a n (inl (k , q , p)) = inl (suc k , suc-≤-suc (≤-trans q (a , refl)) ,
    sym (+-suc (suc a) n) ∙ cong (suc a +_) p)
  step a n (inr (i , j , p)) = inr (i + j , j , sym (·-distribʳ i j (suc a))
    ∙ cong (_+ j · suc a) p
    ∙ cong suc (+-comm _ _ ∙ ·-distribˡ j (suc a) (suc n) ∙ cong (j ·_) (+-suc (suc a) n)))

  two : (n : ℕ) → Case 2 n
  two 0 = inr (1 , 1 , refl)
  two 1 = inl (0 , ≤-refl , refl)
  two (suc (suc n)) = step 1 n (two n)

  three : (n : ℕ) → Case 3 n
  three 0 = inr (1 , 2 , refl)
  three 1 = inr (1 , 1 , refl)
  three 2 = inl (0 , ≤-suc ≤-refl , refl)
  three (suc (suc (suc n))) = step 2 n (three n)

  five : (n : ℕ) → Case 5 n
  five 0 = inr (1 , 4 , refl)
  five 1 = inr (1 , 2 , refl)
  five 2 = inr (2 , 3 , refl)
  five 3 = inr (1 , 1 , refl)
  five 4 = inl (0 , (3 , refl) , refl)
  five (suc (suc (suc (suc (suc n))))) = step 4 n (five n)

module Test (G : Group₀) where
  open Arithmetic
  unit = GroupStr.1g (snd G)
  times : ℕ → fst G → fst G
  times n = pos n ℤ[ G ]·_
  Period : ℕ → fst G → Type
  Period n x = times n x ≡ unit
  Clear : ℕ → fst G → Type
  Clear r x = (n : ℕ) → Period r (times n x) → times n x ≡ unit
  Away : Type₁
  Away = (p : ℕ) → Inverse p 2 → Inverse p 3 → Inverse p 5 → (x : fst G) → Period p x → x ≡ unit

  module At (away : Away) (x : fst G) (a : Clear 2 x) (b : Clear 3 x) (c : Clear 5 x) where
    private
      drop : (m n r : ℕ) → suc n ≤ suc m → Clear r x → Period (suc n) x →
        ((k : ℕ) → suc k ≤ m → Period (suc k) x → x ≡ unit) →
        (Inverse (suc n) r → x ≡ unit) → Case r n → x ≡ unit
      drop m n r le cancel e rec next t with result r n t
      ... | inr i = next i
      ... | inl (k , v , u) = rec k (≤-trans v (pred-≤-pred le))
        (cancel (suc k) (sym (multiply G x r (suc k))
          ∙ cong (λ j → times j x) (·-comm r (suc k) ∙ sym u) ∙ e))

      induction : (m n : ℕ) → suc n ≤ m → Period (suc n) x → x ≡ unit
      induction zero n le _ = Empty.rec (¬-<-zero le)
      induction (suc m) n le e = drop m n 2 le a e (induction m) (λ i →
        drop m n 3 le b e (induction m) (λ j →
        drop m n 5 le c e (induction m) (λ k → away (suc n) i j k x e)
          (five n)) (three n)) (two n)

    abstract
      vanish : (n : ℕ) → Period (suc n) x → x ≡ unit
      vanish n = induction (suc n) n ≤-refl
