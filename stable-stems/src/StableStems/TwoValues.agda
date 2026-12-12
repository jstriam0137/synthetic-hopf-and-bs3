{-# OPTIONS --safe --cubical --guardedness #-}
module StableStems.TwoValues where

-- A product of two cyclic classes may be detected by the two values
-- of a single element killed by 2. Decidable equality is not required.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Mod using (<→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ; rUnitℤ·)

module Cyclic (d : ℕ) {G : Group₀} (e : GroupEquiv (ℤGroup/ (2 + d)) G)
  (a : fst G) (mark : fst (fst e) (1 , tt) ≡ a) where

  coefficient : fst G → ℕ
  coefficient x = fst (invEq (fst e) x)

  private
    q : GroupHom ℤGroup (ℤGroup/ (2 + d))
    q = ℤ→Fin (suc d) , isHomℤ→Fin (suc d)
    f = compGroupHom q (GroupEquiv→GroupHom e)

  abstract
    expand : (x : fst G) → x ≡ pos (coefficient x) ℤ[ G ]· a
    expand x = sym (secEq (fst e) x) ∙ cong (fst (fst e)) (sym residue)
      ∙ cong (fst f) (sym (rUnitℤ·ℤ k)) ∙ homPresℤ· f (pos 1) k ∙ cong (k ℤ[ G ]·_) mark
      where
      k : ℤ
      k = pos (coefficient x)
      residue : fst q k ≡ invEq (fst e) x
      residue = toℕ-injective {k = 2 + d} (<→mod≡id (coefficient x) (2 + d)
        (<ᵗ→< {coefficient x} {2 + d} (snd (invEq (fst e) x))))

module Pair (G : Group₀) (a : fst G) (two : pos 2 ℤ[ G ]· a ≡ GroupStr.1g (snd G)) where
  open GroupStr (snd G)

  Either : fst G → Type₀
  Either x = (x ≡ 1g) ⊎ (x ≡ a)

  abstract
    square : a · a ≡ 1g
    square = cong (a ·_) (sym (·IdR a)) ∙ two

    times : (n : ℕ) → Either (pos n ℤ[ G ]· a)
    times zero = inl refl
    times (suc n) with times n
    ... | inl p = inr (cong (a ·_) p ∙ ·IdR a)
    ... | inr p = inl (cong (a ·_) p ∙ square)

    scale : (n : ℕ) (x : fst G) → Either x → Either (pos n ℤ[ G ]· x)
    scale n x (inl p) = inl (cong (pos n ℤ[ G ]·_) p ∙ rUnitℤ· G (pos n))
    scale n x (inr p) = subst (λ y → Either (pos n ℤ[ G ]· y)) (sym p) (times n)

    closed : (x y : fst G) → Either x → Either y → Either (x · y)
    closed x y (inl p) q = subst Either (sym (cong (_· y) p ∙ ·IdL y)) q
    closed x y p (inl q) = subst Either (sym (cong (x ·_) q ∙ ·IdR x)) p
    closed x y (inr p) (inr q) = inl (cong₂ _·_ p q ∙ square)
