{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SaturatedImage where

-- Passing an exact sequence modulo p. A projection with as many
-- distinct p-torsion values as there could be in its target hits
-- the entire p-torsion subgroup. The kernel condition used in the
-- next degree only concerns divisions inside the kernel itself.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
open import ThreeByThree using (Period)
open import SaturatedKernel using (Part; Hits; DividesKernel)
import ScalarDivision
open IsGroupHom

module _ {A B : Group₀} (p n : ℕ) (f : GroupHom A B)
  (upper : Bound n (Part p B)) (h : Hits n p f) where
  open Hits h
  abstract
    covers : (x : fst B) → Period p B x → isInIm f x
    covers x t = T.rec T.squash₁ (λ { (i , e) → subst (isInIm f) (cong fst e) (image i) })
      (exhausts upper (λ i → elem i , small i) (λ s → distinct (cong fst s)) (x , t))

module Along (p : ℕ) {A B C U H : Group₀} (c : Comm H) (i : GroupHom A B)
  (d : GroupHom B C) (j : GroupHom C U)
  (ker : (x : fst B) → isInKer d x → isInIm i x)
  (zero : (x : fst C) → isInIm d x → isInKer j x)
  (exact : (x : fst C) → isInKer j x → isInIm d x)
  (r : GroupHom B H) where
  module D = ScalarDivision.At H c p
  private
    module L = GroupStr (snd B)
    module R = GroupStr (snd C)

  abstract
    divide : ((x : fst A) → D.Has (fst r (fst i x))) →
      DividesKernel p j → (x : fst B) → D.Has (fst r x)
    divide left right x = T.rec T.squash₁ (λ { (z , a , e) → T.rec T.squash₁
      (λ { (v , q) → adjust v (homPresℤ· d v (pos p) ∙ cong (pos p ℤ[ C ]·_) q ∙ a) })
      (exact z e) }) (right (fst d x) (zero _ T.∣ x , refl ∣₁))
      where
      adjust : (v : fst B) → fst d (pos p ℤ[ B ]· v) ≡ fst d x → D.Has (fst r x)
      adjust v q = T.rec T.squash₁ (λ { (w , e) →
        subst D.Has (sym (pres· (snd r) _ _)
          ∙ cong (fst r) (cong (L._· (pos p ℤ[ B ]· v)) e
            ∙ sym (L.·Assoc _ _ _) ∙ cong (x L.·_) (L.·InvL _) ∙ L.·IdR _))
          (D.combine _ _ (left w) T.∣ fst r v , sym (homPresℤ· r v (pos p)) ∣₁) })
        (ker (x L.· L.inv (pos p ℤ[ B ]· v)) (pres· (snd d) _ _
          ∙ cong (fst d x R.·_) (presinv (snd d) _ ∙ cong R.inv q) ∙ R.·InvR _))
