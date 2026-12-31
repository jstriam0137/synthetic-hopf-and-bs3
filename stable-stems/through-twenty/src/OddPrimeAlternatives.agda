{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddPrimeAlternatives where

-- Among odd primes below twelve, reserve 3 and one further
-- prime. A test is needed only for the two remaining primes.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀)
open import PrimaryVanishing using (Free)
open import FirstPrimeCharts using (Prime)

module At (G : Group₀) (m : ℕ)
  (five : (5 ≡ m) ⊎ Free 5 G) (seven : (7 ≡ m) ⊎ Free 7 G)
  (eleven : (11 ≡ m) ⊎ Free 11 G)
  (above : (i : ℕ) → Prime (12 + i) → Free (12 + i) G) where

  abstract
    outside : (i : ℕ) → Prime (3 + i) → ((3 + i) ≡ 3) ⊎ (((3 + i) ≡ m) ⊎ Free (3 + i) G)
    outside 0 _ = inl refl
    outside 1 p = Empty.rec (snd p 2 2 (0 , refl) (1 , refl) refl)
    outside 2 _ = inr five
    outside 3 p = Empty.rec (snd p 2 3 (0 , refl) (3 , refl) refl)
    outside 4 _ = inr seven
    outside 5 p = Empty.rec (snd p 2 4 (0 , refl) (5 , refl) refl)
    outside 6 p = Empty.rec (snd p 3 3 (1 , refl) (5 , refl) refl)
    outside 7 p = Empty.rec (snd p 2 5 (0 , refl) (7 , refl) refl)
    outside 8 _ = inr eleven
    outside (suc (suc (suc (suc (suc (suc (suc (suc (suc i))))))))) p = inr (inr (above i p))
