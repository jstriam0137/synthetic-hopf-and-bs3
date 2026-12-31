{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DesuspendPowers where

-- Iterate the suspension isomorphism in its stable range and transport
-- the exponent bound back down to the original space.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-suc; suc-≤-suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Susp using (Susp^'; Susp∙; north)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·; _ℤ[_]·_)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import SuspendedClasses using (step)
open import StemSeven.NineRunExcision using (c-up)
open import CofibrePowers using (Power; based)

private
  abstract
    shift : (r m n : ℕ) → 2 + n ≤ m + suc m → 2 + (r + n) ≤ (r + m) + suc (r + m)
    shift 0 m n p = p
    shift (suc r) m n p = subst (suc (2 + (r + n)) ≤_)
      (cong suc (sym (+-suc (r + m) (suc (r + m))))) (≤-suc (suc-≤-suc (shift r m n p)))

    height : (r m : ℕ) → r + (2 + m) ≡ 2 + (r + m)
    height 0 m = refl
    height (suc r) m = cong suc (height r m)

abstract
  raise : (r m n k : ℕ) {X : Pointed₀} → isConnected (2 + m) (typ X) → 2 + n ≤ m + suc m →
    Power n k (typ X) → Power (r + n) k (Susp^' r (typ X))
  raise 0 m n k c p e = e
  raise (suc r) m n k {X} c p e = based _ k {X = Susp∙ Z} conn
    (λ x → let g = step (Z , b) (r + m) (r + n) high (shift r m n p)
               h = GroupEquiv→GroupHom g
           in cong (pos k ℤ[ π'Gr (suc (r + n)) (Susp∙ Z) ]·_) (sym (secEq (fst g) x))
             ∙ sym (homPresℤ· h (invEq (fst g) x) (pos k))
             ∙ cong (fst h) (raise r m n k {X} c p e b _) ∙ IsGroupHom.pres1 (snd h))
    where
    Z : Type₀
    Z = Susp^' r (typ X)
    pole : (u : ℕ) → Susp^' u (typ X)
    pole 0 = pt X
    pole (suc _) = north
    b : Z
    b = pole r
    high : isConnected (2 + (r + m)) Z
    high = subst (λ j → isConnected j Z) (height r m) (c-up r (2 + m) c)
    conn : isConnected 2 (typ (Susp∙ Z))
    conn = isConnectedSubtr 2 (suc (r + m)) (subst (λ j → isConnected j (typ (Susp∙ Z)))
      (+-comm 2 (suc (r + m))) (c-up 1 (2 + (r + m)) high))

  down : (r m n k : ℕ) {X : Type₀} → isConnected (2 + m) X → 2 + n ≤ m + suc m →
    Power (r + n) k (Susp^' r X) → Power n k X
  down 0 m n k c p e = e
  down (suc r) m n k {X} c p e = down r m n k c p
    (λ b x → let g = step (Susp^' r X , b) (r + m) (r + n)
                   (subst (λ j → isConnected j (Susp^' r X)) (height r m) (c-up r (2 + m) c))
                   (shift r m n p)
                 h = GroupEquiv→GroupHom g
             in sym (retEq (fst g) _) ∙ cong (invEq (fst g))
               (homPresℤ· h x (pos k) ∙ e north _ ∙ sym (IsGroupHom.pres1 (snd h))) ∙ retEq (fst g) _)
