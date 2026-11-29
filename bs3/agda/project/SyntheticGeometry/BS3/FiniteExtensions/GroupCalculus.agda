{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Properties
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)

module Operations {ℓ : Level} (G : Group ℓ) where
  open GroupStr (G .snd) public
  open GroupTheory G public
  power : G .fst → ℕ → G .fst
  power x zero = 1g
  power x (suc n) = x · power x n

  power-sum : (x : G .fst) (m n : ℕ)
    → power x (m + n) ≡ power x m · power x n
  power-sum x zero n = sym (·IdL (power x n))
  power-sum x (suc m) n = cong (x ·_) (power-sum x m n)
    ∙ ·Assoc x (power x m) (power x n)

  power-step-right : (x : G .fst) (n : ℕ)
    → power x (suc n) ≡ power x n · x
  power-step-right x zero = ·IdR x ∙ sym (·IdL x)
  power-step-right x (suc n) = cong (x ·_) (power-step-right x n)
    ∙ ·Assoc x (power x n) x

  power-two : (x : G .fst) → power x 2 ≡ x · x
  power-two x = cong (x ·_) (·IdR x)

  power-four : (x : G .fst) → power x 4 ≡ (x · x) · (x · x)
  power-four x = power-sum x 2 2 ∙ cong₂ _·_ (power-two x) (power-two x)

  power-inverse : (x : G .fst) (n : ℕ)
    → power (inv x) n ≡ inv (power x n)
  power-inverse x zero = sym inv1g
  power-inverse x (suc n) = power-step-right (inv x) n
    ∙ cong (_· inv x) (power-inverse x n)
    ∙ sym (invDistr x (power x n))

  cancel-tail : (a b : G .fst) → (a · b) · inv b ≡ a
  cancel-tail a b = sym (·Assoc a b (inv b))
    ∙ cong (a ·_) (·InvR b) ∙ ·IdR a

  cancel-inverse-tail : (a b : G .fst) → (a · inv b) · b ≡ a
  cancel-inverse-tail a b = sym (·Assoc a (inv b) b)
    ∙ cong (a ·_) (·InvL b) ∙ ·IdR a

  recover-right : (a b c : G .fst) → a · inv b ≡ c → a ≡ c · b
  recover-right a b c p = sym (cancel-inverse-tail a b) ∙ cong (_· b) p

  cancel-head : (a b : G .fst) → inv a · (a · b) ≡ b
  cancel-head a b = ·Assoc (inv a) a b ∙ cong (_· b) (·InvL a) ∙ ·IdL b

  conjugate : G .fst → G .fst → G .fst
  conjugate y x = (y · x) · inv y

  conjugate-product : (y a b : G .fst)
    → conjugate y (a · b) ≡ conjugate y a · conjugate y b
  conjugate-product y a b =
    cong (_· inv y) (·Assoc y a b)
    ∙ sym (·Assoc (y · a) b (inv y))
    ∙ cong ((y · a) ·_) (sym (cancel-head y (b · inv y)))
    ∙ cong ((y · a) ·_) (cong (inv y ·_) (·Assoc y b (inv y)))
    ∙ ·Assoc (y · a) (inv y) ((y · b) · inv y)

  conjugation : G .fst → GroupHom G G
  conjugation y = conjugate y , makeIsGroupHom (conjugate-product y)

  fixed-conjugate : (y x : G .fst) → y · x ≡ x · y → conjugate y x ≡ x
  fixed-conjugate y x p = cong (_· inv y) p ∙ cancel-tail x y

  commutes-product : (g a b : G .fst) → g · a ≡ a · g → g · b ≡ b · g
    → g · (a · b) ≡ (a · b) · g
  commutes-product g a b pa pb = ·Assoc g a b ∙ cong (_· b) pa
    ∙ sym (·Assoc a g b) ∙ cong (a ·_) pb ∙ ·Assoc a b g

  commutes-inverse : (g a : G .fst) → g · a ≡ a · g → g · inv a ≡ inv a · g
  commutes-inverse g a p = ·CancelL a
    (·Assoc a g (inv a) ∙ cong (_· inv a) (sym p) ∙ cancel-tail g a
      ∙ sym (·Assoc a (inv a) g ∙ cong (_· g) (·InvR a) ∙ ·IdL g))

power-natural : {ℓ ℓ' : Level} {G : Group ℓ} {H : Group ℓ'}
  (h : GroupHom G H) (x : G .fst) (n : ℕ)
  → h .fst (Operations.power G x n) ≡ Operations.power H (h .fst x) n
power-natural h x zero = IsGroupHom.pres1 (h .snd)
power-natural {H = H} h x (suc n) = IsGroupHom.pres· (h .snd) _ _
  ∙ cong (GroupStr._·_ (H .snd) (h .fst x)) (power-natural h x n)

module DicyclicPeriod {ℓ : Level} (G : Group ℓ) (x y : G .fst) (n : ℕ)
  (half : Operations.power G x n ≡ GroupStr._·_ (G .snd) y y)
  (reverse : Operations.conjugate G y x ≡ GroupStr.inv (G .snd) x) where
  open Operations G
  conjugate-power : conjugate y (power x n) ≡ inv (power x n)
  conjugate-power = power-natural (conjugation y) x n
    ∙ cong (λ a → power a n) reverse ∙ power-inverse x n

  half-fixed : conjugate y (power x n) ≡ power x n
  half-fixed = cong (conjugate y) half
    ∙ fixed-conjugate y (y · y) (·Assoc y y y) ∙ sym half

  period : power x (n + n) ≡ 1g
  period = power-sum x n n
    ∙ cong (power x n ·_) (sym half-fixed ∙ conjugate-power)
    ∙ ·InvR (power x n)
