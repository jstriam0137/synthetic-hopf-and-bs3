{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.SquarefreeSingletonRead where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as E
import Cubical.Data.FinData as F
import HopfInvariantOne.Algebra.SquarefreeBlockCoefficient as B

module At (n : ℕ) (read : F.Fin n → F.Fin n → Bool) (one : ∀ i → read i i ≡ true)
  (off : ∀ i j → (i ≡ j → E.⊥) → read i j ≡ false) where
  reads : ∀ i j → read i j ≡ B.At.match n i j
  reads i j with F.discreteFin i j
  ... | yes e = subst (λ j → read i j ≡ true) e (one i)
  ... | no ne = off i j ne
  singleton : ∀ j i → read i j ≡ B.At.match n j i
  singleton j i with F.discreteFin j i
  ... | yes e = subst (λ j → read i j ≡ true) (sym e) (one i)
  ... | no ne = off i j (λ p → ne (sym p))
