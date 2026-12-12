{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CancelFortyEight where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_; ·-identityʳ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.Residues using (reduce)
open import StemThree.TwoPrimaryReadout using (multiply)

private
  R = ℤGroup/ 5
  one : Fin 5
  one = 1 , tt
  residue : (n : ℕ) → fst (pos n ℤ[ R ]· one) ≡ n mod 5
  residue n = reduce 4 one n ∙ cong (_mod 5) (·-identityʳ n)

  -- Multiplication by 2 is the inverse of multiplication by 48 modulo five.
  inverse : pos 48 ℤ[ R ]· (2 , tt) ≡ one
  inverse = toℕ-injective {k = 5} (reduce 4 (2 , tt) 48)

abstract
  cancel : (n : ℕ) → (n · 48) mod 5 ≡ 0 → n mod 5 ≡ 0
  cancel n p = sym (residue n) ∙ cong fst
    (cong (pos n ℤ[ R ]·_) (sym inverse) ∙ sym (multiply R (2 , tt) n 48)
     ∙ cong (pos (n · 48) ℤ[ R ]·_) (sym two)
     ∙ sym (multiply R one (n · 48) 2)
     ∙ cong (λ k → pos k ℤ[ R ]· one) (Cubical.Data.Nat.·-comm (n · 48) 2)
     ∙ multiply R one 2 (n · 48)
     ∙ cong (pos 2 ℤ[ R ]·_) (toℕ-injective {k = 5} {fk = 0 , tt} (residue (n · 48) ∙ p))
     ∙ rUnitℤ· R (pos 2))
    where
    two : pos 2 ℤ[ R ]· one ≡ (2 , tt)
    two = toℕ-injective {k = 5} (residue 2)
