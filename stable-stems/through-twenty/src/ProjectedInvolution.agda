{-# OPTIONS --safe --cubical --guardedness #-}
module ProjectedInvolution where

-- A section of the order-two point in C₆ removes the James
-- quotient from the test for an exponent-two group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import ThreeByThree using (Period)
import EvenResidual
open IsGroupHom

C₆ = ℤGroup/ 6

private
  split : (x : fst C₆) →
    (pos 3 ℤ[ C₆ ]· x ≡ (0 , tt)) ⊎ (pos 3 ℤ[ C₆ ]· x ≡ (3 , tt))
  split (0 , tt) = inl refl
  split (1 , tt) = inr refl
  split (2 , tt) = inl refl
  split (3 , tt) = inr refl
  split (4 , tt) = inl refl
  split (5 , tt) = inr refl
  split (suc (suc (suc (suc (suc (suc k))))) , ())

module At {G Y : Group₀} (c : Comm G) (d : GroupHom G Y)
  (e : GroupEquiv C₆ Y) (v : fst G) (t : Period 2 G v)
  (q : fst d v ≡ fst (fst e) (3 , tt)) where
  module A = GroupStr (snd G)
  module B = GroupStr (snd Y)
  module F = EvenResidual.At G c
  private
    f = GroupEquiv→GroupHom e
    abstract
      read : (x : fst G) → (isInKer d (pos 3 ℤ[ G ]· x)) ⊎
        (fst d (pos 3 ℤ[ G ]· x) ≡ fst d v)
      read x = let y = invEq (fst e) (fst d x) in
        value (pos 3 ℤ[ C₆ ]· y)
          (homPresℤ· d x (pos 3) ∙ cong (pos 3 ℤ[ Y ]·_) (sym (secEq (fst e) (fst d x)))
            ∙ sym (homPresℤ· f y (pos 3))) (split y)
        where
        value : (w : fst C₆) → fst d (pos 3 ℤ[ G ]· x) ≡ fst f w →
          (w ≡ (0 , tt)) ⊎ (w ≡ (3 , tt)) →
          (isInKer d (pos 3 ℤ[ G ]· x)) ⊎ (fst d (pos 3 ℤ[ G ]· x) ≡ fst d v)
        value w p (inl a) = inl (p ∙ cong (fst f) a ∙ pres1 (snd f))
        value w p (inr a) = inr (p ∙ cong (fst f) a ∙ sym q)

  abstract
    full : ((x : fst G) → isInKer d x → F.Fits x) → (x : fst G) → F.Fits x
    full ker x = F.odd 1 x (go (pos 3 ℤ[ G ]· x) (read x))
      where
      go : (y : fst G) → isInKer d y ⊎ (fst d y ≡ fst d v) → F.Fits y
      go y (inl a) = ker y a
      go y (inr a) = F.undo y v (F.involution v t) (ker _
        (pres· (snd d) y (A.inv v) ∙ cong₂ B._·_ a (presinv (snd d) v) ∙ B.·InvR _))
