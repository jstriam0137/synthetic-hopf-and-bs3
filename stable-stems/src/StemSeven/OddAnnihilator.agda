{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.OddAnnihilator where

-- The odd torsion subgroup is exactly the kernel of 15, even
-- without a bound on the cardinality of the two-primary subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.StableSplit using (Period)
import StemSeven.TorsionTransfer as TT

module For (A : Group₀) (period : Period A 1920) where
  private
    module L = GroupStr (snd A)
    inv : (r : ℕ) → TT.Inverse (suc (2 · r)) 128
    inv r = TT.compose {m = 8} {n = 16} (TT.eight r) (TT.sixteen r)
  abstract
    odd : (r : ℕ) (x : fst A) → pos (suc (2 · r)) ℤ[ A ]· x ≡ L.1g →
      pos 15 ℤ[ A ]· x ≡ L.1g
    odd r x p = sym (snd (inv r) A (pos 15 ℤ[ A ]· x)
        (sym (multiply A x (suc (2 · r)) 15) ∙ cong (λ m → pos m ℤ[ A ]· x) (·-comm (suc (2 · r)) 15)
        ∙ multiply A x 15 (suc (2 · r)) ∙ cong (pos 15 ℤ[ A ]·_) p ∙ rUnitℤ· A (pos 15)))
      ∙ cong (pos (fst (inv r)) ℤ[ A ]·_) (sym (multiply A x 128 15) ∙ period x)
      ∙ rUnitℤ· A (pos (fst (inv r)))

abstract
  shorter : {S G : Group₀} (E : GroupHom S G)
    → ((y : fst S) → pos 30 ℤ[ G ]· fst E y ≡ GroupStr.1g (snd G))
    → ((x : fst G) → isInIm E (pos 16 ℤ[ G ]· x)) → Period G 480
  shorter {G = G} E e down x = multiply G x 30 16 ∙ T.rec (GroupStr.is-set (snd G) _ _)
    (λ { (y , p) → cong (pos 30 ℤ[ G ]·_) (sym p) ∙ e y }) (down x)
