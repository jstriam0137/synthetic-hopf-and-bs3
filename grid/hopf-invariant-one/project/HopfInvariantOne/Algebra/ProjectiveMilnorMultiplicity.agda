{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveMilnorMultiplicity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +∸)
open import Cubical.Data.Vec.Base using ([]; _∷_; map; replicate)
import Cubical.Data.List.Base as L
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
open import HopfInvariantOne.Algebra.ProjectiveLeadingCartanStep using (Heights; apply)
open import HopfInvariantOne.Algebra.ProjectiveLeadingPrefix using (module Extension)
open import HopfInvariantOne.Algebra.ProjectiveLeadingAdmissiblePlan using (Plan; start; square)
open import HopfInvariantOne.Algebra.ProjectiveLeadingWordRecovery using (charge; undo; last-degree)
import HopfInvariantOne.Algebra.MilnorAdmissibleExponents as Digits

digit : ℕ → L.List ℕ → ℕ
digit j L.[] = 0
digit zero (a L.∷ v) = a
digit (suc j) (a L.∷ v) = digit j v
private
  equal : ℕ → ℕ → ℕ
  equal zero zero = 1
  equal zero (suc h) = 0
  equal (suc j) zero = 0
  equal (suc j) (suc h) = equal j h
copies : ∀ {n} → ℕ → Heights n → ℕ
copies j [] = 0
copies j (zero ∷ xs) = copies j xs
copies j (suc h ∷ xs) = equal j h + copies j xs
private
  no-positive : ∀ n j → copies j (replicate {n = n} 0) ≡ 0
  no-positive zero j = refl
  no-positive (suc n) j = no-positive n j
  demote : ∀ {n} j (xs : Heights n) → copies (suc j) xs ≡ copies j (map predℕ xs)
  demote j [] = refl
  demote j (zero ∷ xs) = demote j xs
  demote j (suc zero ∷ xs) = demote j xs
  demote j (suc (suc h) ∷ xs) = cong (equal j h +_) (demote j xs)
  algebra : ∀ a b c → (a + a) + (b + (c + c)) ≡ b + ((a + c) + (a + c))
  algebra a b c = solveℕ!
  split : ∀ {n} (xs : Heights n) → charge xs ≡ copies zero xs + Digits.twice (charge (map predℕ xs))
  split [] = refl
  split (zero ∷ xs) = split xs
  split (suc zero ∷ xs) = cong suc (split xs)
  split (suc (suc h) ∷ xs) = cong (twoPower (suc h) +_) (split xs) ∙ algebra (twoPower h) _ _
  zero-charge : ∀ n → charge (replicate {n = n} 0) ≡ 0
  zero-charge zero = refl
  zero-charge (suc n) = zero-charge n
  amount : ∀ {n w xs} → Plan n w xs → charge xs ≡ Digits.head w
  amount {n = n} start = zero-charge n
  amount (square past e) = last-degree (Extension.prefix e) ∙ Extension.square-degree e

histogram : ∀ {n w xs} → Plan n w xs → (j : ℕ) → copies j xs ≡ digit j (Digits.to-exponents w)
histogram {n = n} start j = no-positive n j
histogram (square {xs = xs} {a = a} past e) zero =
  sym (+∸ (copies 0 ys) h) ∙ cong (_∸ h) (sym (split ys) ∙ amount (square past e))
  ∙ cong (a ∸_) (cong Digits.twice (cong charge (undo (Extension.prefix e)) ∙ amount past))
  where
  ys = apply xs (Extension.choice e)
  h = Digits.twice (charge (map predℕ ys))
histogram (square {xs = xs} past e) (suc j) = demote j (apply xs (Extension.choice e))
  ∙ cong (copies j) (undo (Extension.prefix e)) ∙ histogram past j
