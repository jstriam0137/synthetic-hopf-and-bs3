{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimeSupport where

-- A bounded class is q-primary once no prime other than q
-- can kill a nonzero multiple of it.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import PrimeUnits using (Prime)

private module PrimeInduction where
  -- A multiplicative property of positive natural numbers can be
  -- proved one prime at a time. No factorization data are assumed.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; ·-comm; snotz; 0≡m·0; discreteℕ)
  open import Cubical.Data.Nat.Order using
    (_<_; _≤_; ≤-refl; ≤-split; <-wellfounded; <-trans; ≤-trans; suc-≤-suc; pred-≤-pred;
     zero-≤; ≤SumLeft; ≤-sucℕ; ¬-<-zero; <SumLeft)
  open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; zero-charac-gen; ≡remainder+quotient)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_; yes; no)
  open import Cubical.Induction.WellFounded using (module WFI)
  import Cubical.Data.Empty as Empty

  private
    module Test (n : ℕ) where
      p = 2 + n
      Above : ℕ → Type
      Above d = (i : ℕ) → i < d → ¬ p mod (2 + i) ≡ 0
      Factors = Σ[ a ∈ ℕ ] Σ[ b ∈ ℕ ] (suc a < p) × (suc b < p) × (suc a · suc b ≡ p)

      step : (d : ℕ) → Above d → ¬ p mod (2 + d) ≡ 0 → Above (suc d)
      step d prev nz i h with ≤-split (pred-≤-pred h)
      ... | inl l = prev i l
      ... | inr e = subst (λ y → ¬ p mod (2 + y) ≡ 0) (sym e) nz

      factor : (d k : ℕ) → d < n → (2 + d) · k ≡ p → Factors
      factor d zero h e = Empty.rec (snotz (sym (0≡m·0 (2 + d) ∙ e)))
      factor d (suc k) h e = suc d , k , suc-≤-suc (suc-≤-suc h) ,
        subst (suc k <_) e (<SumLeft {n = suc k} {k = k + d · suc k}) , e

      search : (d : ℕ) → d ≤ n → Above d ⊎ Factors
      search zero _ = inl (λ _ h → Empty.rec (¬-<-zero h))
      search (suc d) h with search d (≤-trans ≤-sucℕ h)
      ... | inr fs = inr fs
      ... | inl prev with discreteℕ (p mod (2 + d)) 0
      ...   | no nz = inl (step d prev nz)
      ...   | yes z = inr (factor d (quotient p / (2 + d)) h
          (cong (_+ (2 + d) · (quotient p / (2 + d))) (sym z)
            ∙ ≡remainder+quotient (2 + d) p))

      prime : Above n → Prime p
      fst (prime t) = suc-≤-suc (suc-≤-suc zero-≤)
      snd (prime t) zero k low high e = ¬-<-zero low
      snd (prime t) 1 k low high e = ¬-<-zero (pred-≤-pred low)
      snd (prime t) (suc (suc i)) k low high e = t i (pred-≤-pred (pred-≤-pred high))
        (cong (_mod (2 + i)) (sym e ∙ ·-comm (2 + i) k) ∙ zero-charac-gen (2 + i) k)

  module _ {ℓ : Level} (P : ℕ → Type ℓ) (one : P 1)
    (product : (a b : ℕ) → P a → P b → P (a · b))
    (base : (p : ℕ) → Prime p → P p) where
    private
      module Ind = WFI <-wellfounded

      extend : (n : ℕ) → ((m : ℕ) → m < n → P (suc m)) → P (suc n)
      extend zero _ = one
      extend (suc n) rec with Test.search n n ≤-refl
      ... | inl t = base _ (Test.prime n t)
      ... | inr (a , b , h , k , e) = subst P e
        (product _ _ (rec a (pred-≤-pred h)) (rec b (pred-≤-pred k)))

    abstract
      positive : (n : ℕ) → P (suc n)
      positive = Ind.induction {P = λ j → P (suc j)} extend

open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; _^_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimeTransfer using (Reduced)
open import PrimaryVanishing using (Free)
open import ThreeByThree using (Period)

import PowerTorsion

module At {G : Group₀} (c : Comm G) (q : ℕ) where
  module Q = PowerTorsion.At {G} c q
  private
    module A = GroupStr (snd G)
    module M = Torsion G c
    t : ℕ → fst G → fst G
    t n x = pos n ℤ[ G ]· x

  Clear : ℕ → fst G → Type
  Clear n x = (k : ℕ) → Period n G (t k x) → t k x ≡ A.1g

  abstract
    free : (n : ℕ) → Free n G → (x : fst G) → Clear n x
    free n h x k = h _

    reduced : (m : ℕ) → Reduced m G → (x : fst G) → Clear m (t m x)
    reduced m h x k e = a ∙ h (t k x) (cong (t m) (sym a) ∙ e)
      where
      a : t k (t m x) ≡ t m (t k x)
      a = homPresℤ· (M.scale k) x (pos m)

  module For (x : fst G) (outside : (p : ℕ) → Prime p → (p ≡ q) ⊎ Clear p x) where
    private
      P : ℕ → Type
      P n = (k : ℕ) → Period n G (t k x) → Q.Primary (t k x)

      first : P 1
      first k h = T.∣ 0 , h ∣₁

      prime : (p : ℕ) → Prime p → P p
      prime p a k e with outside p a
      ... | inl z = Q.torsion _ (subst (λ n → Period n G (t k x)) z e)
      ... | inr h = subst Q.Primary (sym (h k e)) Q.identity

      combine : (m n : ℕ) → P m → P n → P (m · n)
      combine m n f g k h = T.rec T.squash₁ step
        (f (n · k) (cong (t m) (multiply G x n k) ∙ sym (multiply G (t k x) m n) ∙ h))
        where
        step : (Σ[ j ∈ ℕ ] Period (q ^ j) G (t (n · k) x)) → Q.Primary (t k x)
        step (j , b) = T.map (λ { (i , v) → i + j , Q.lift-period (t k x) i j
          (cong (t (q ^ i)) (sym (multiply G x (q ^ j) k)) ∙ v) })
          (g ((q ^ j) · k) (cong (t n) (multiply G x (q ^ j) k)
            ∙ homPresℤ· (M.scale n) (t k x) (pos (q ^ j))
            ∙ cong (t (q ^ j)) (sym (multiply G x n k)) ∙ b))

    abstract
      primary : (n : ℕ) → Period (suc n) G x → Q.Primary x
      primary n h = subst Q.Primary (A.·IdR x)
        (PrimeInduction.positive P first combine prime n 1 (cong (t (suc n)) (A.·IdR x) ∙ h))
