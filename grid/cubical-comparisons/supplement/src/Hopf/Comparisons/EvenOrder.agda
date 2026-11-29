{-# OPTIONS --safe --cubical #-}
module Hopf.Comparisons.EvenOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; snotz)
  renaming (_·_ to _×ℕ_; ·-comm to ×ℕ-comm)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_; <ᵗ-+)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Algebra.Group.Base
open import HopfStable.QuaternionicOrder

private
  splitBound : (n m a : ℕ) → a <ᵗ n + m →
    (a <ᵗ n) ⊎ (Σ (Fin m) (λ r → a ≡ n + fst r))
  splitBound zero m a below = inr ((a , below) , refl)
  splitBound (suc n) m zero below = inl tt
  splitBound (suc n) m (suc a) below with splitBound n m a below
  ... | inl low = inl low
  ... | inr (r , position) = inr (r , cong suc position)

module _ {ℓ : Level} (G : Group ℓ) (x : fst G) (n : ℕ) where
  private
    k = suc n
    d = k + k
    open GroupStr (snd G)
    open HasExactOrder

    squarePower : (a : ℕ) → pow G (a + a) x ≡ pow G a (pow G 2 x)
    squarePower a = cong (λ j → pow G j x)
      (sym (×ℕ-comm a 2 ∙ cong (a +_) (+-zero a))) ∙ pow-mul G a 2 x

  module _ (o : HasExactOrder G d (pow G 2 x)) where
    private
      doubleKilled : (a : ℕ) → pow G a x ≡ 1g → pow G a (pow G 2 x) ≡ 1g
      doubleKilled a h = pow-swap G a 2 x ∙ cong (pow G 2) h ∙ pow-unit G 2

      middleImpossible : pow G d x ≡ 1g → ⊥
      middleImpossible h = snotz (minimal o (k , <ᵗ-+ {n = k} {k = n})
        (sym (squarePower k) ∙ h))

      least : (v : Fin (d + d)) → pow G (fst v) x ≡ 1g → fst v ≡ 0
      least (a , below) kills with splitBound d d a below
      ... | inl low = minimal o (a , low) (doubleKilled a kills)
      ... | inr (r , ar) = Empty.rec (middleImpossible (sym (cong (λ j → pow G j x) atMiddle) ∙ kills))
        where
        remainderZero : fst r ≡ 0
        remainderZero = minimal o r
          (sym (pow-period G d (fst r) (pow G 2 x) (annihilates o))
           ∙ sym (cong (λ j → pow G j (pow G 2 x)) ar)
           ∙ doubleKilled a kills)
        atMiddle : a ≡ d
        atMiddle = ar ∙ cong (d +_) remainderZero ∙ +-zero d

    doubleEvenOrder : HasExactOrder G (d + d) x
    HasExactOrder.positive doubleEvenOrder = tt
    HasExactOrder.annihilates doubleEvenOrder = squarePower d ∙ HasExactOrder.annihilates o
    HasExactOrder.minimal doubleEvenOrder = least
