{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.Residues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int using (pos; pos·pos)
open import Cubical.Data.Bool.Base using (Bool; Bool→Type; true; _and_)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·≡·; homPresℤ·)

-- Reflect a machine-computed finite conjunction back to its individual cases.
all : ℕ → (ℕ → Bool) → Bool
all 0 f = true
all (suc n) f = f 0 and all n (λ i → f (suc i))

left : (a b : Bool) → Bool→Type (a and b) → Bool→Type a
left true b p = tt

right : (a b : Bool) → Bool→Type (a and b) → Bool→Type b
right true b p = p

each : (n : ℕ) (f : ℕ → Bool) → Bool→Type (all n f)
  → (i : Fin n) → Bool→Type (f (fst i))
each (suc n) f p (0 , _) = left (f 0) (all n (λ k → f (suc k))) p
each (suc n) f p (suc j , q) = each n (λ k → f (suc k))
  (right (f 0) (all n (λ k → f (suc k))) p) (j , q)

-- Read the group power as an ordinary natural remainder.
reduce : (n : ℕ) (i : Fin (suc n)) (a : ℕ)
  → fst (pos a ℤ[ ℤGroup/ (suc n) ]· i) ≡ (a · fst i) mod (suc n)
reduce n i a = cong fst
  (cong (pos a ℤ[ ℤGroup/ (suc n) ]·_) (sym id)
  ∙ sym (homPresℤ· q (pos (fst i)) (pos a))
  ∙ cong (fst q) (sym (ℤ·≡· (pos a) (pos (fst i))) ∙ sym (pos·pos a (fst i))))
  where
  q : GroupHom ℤGroup (ℤGroup/ (suc n))
  q = ℤ→Fin n , isHomℤ→Fin n
  id : fst q (pos (fst i)) ≡ i
  id = toℕ-injective {k = (suc n)}
    (<→mod≡id (fst i) (suc n) (<ᵗ→< {n = fst i} {m = (suc n)} (snd i)))

