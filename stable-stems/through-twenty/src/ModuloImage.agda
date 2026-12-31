{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ModuloImage where

-- Propagate divisibility of the image of a homomorphism, without
-- assuming divisibility of every element in its source.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Reflects)
open import MultipleLift using (Divides)
open import RelativeMultiple using (Divisible; Killed)
import ScalarDivision
import SaturatedImage
import TorsionLifts
open IsGroupHom

module At (p : ℕ) {H : Group₀} (c : Comm H) where
  module D = ScalarDivision.At H c p

  module Exact {A B C U V : Group₀} (i : GroupHom A B) (d : GroupHom B C)
    (j : GroupHom C U) (f : GroupHom U V)
    (ker : (x : fst B) → isInKer d x → isInIm i x)
    (zero : (x : fst C) → isInIm d x → isInKer j x)
    (exact : (x : fst C) → isInKer j x → isInIm d x)
    (last : (x : fst U) → isInIm j x → isInKer f x)
    (r : GroupHom B H) where
    private module M = SaturatedImage.Along p c i d j ker zero exact r
    abstract
      divide : ((x : fst A) → D.Has (fst r (fst i x))) →
        Divisible p C → Reflects p f → (x : fst B) → D.Has (fst r x)
      divide left right detect = M.divide left λ x e → T.map
        (λ { (z , a) → z , a , detect _ (sym (homPresℤ· j z (pos p)) ∙ cong (fst j) a ∙ e)
          (last _ T.∣ z , refl ∣₁) }) (right x)

  module Split {A B C : Group₀} (i : GroupHom A B) (d : GroupHom B C)
    (a : Divides p d) (b : Divides p (compGroupHom i d))
    (r : GroupHom B H) where
    private
      module L = GroupStr (snd B)
      module R = GroupStr (snd C)

    abstract
      divide : (k m n : ℕ) → m · k ≡ suc (p · n) → Killed (p · k) C
        → ((x : fst A) → D.Has (fst r (fst i x))) → (x : fst B) → D.Has (fst r x)
      divide k m n e small left x = D.drop k m n e (fst r x)
        (subst D.Has (homPresℤ· r x (pos k)) (T.rec T.squash₁
          (λ { (w , t , q) → adjust w q })
          (TorsionLifts.lift (compGroupHom i d) p b (fst d y)
            (cong (pos p ℤ[ C ]·_) (homPresℤ· d x (pos k))
              ∙ sym (multiply C _ p k) ∙ small _))))
        where
        y : fst B
        y = pos k ℤ[ B ]· x
        adjust : (w : fst A) → fst d (fst i w) ≡ fst d y → D.Has (fst r y)
        adjust w q = T.rec T.squash₁ (λ { (v , t , _) →
          subst D.Has (sym (pres· (snd r) _ _)
            ∙ cong (fst r) (cong (L._· fst i w) t
              ∙ sym (L.·Assoc _ _ _) ∙ cong (y L.·_) (L.·InvL _) ∙ L.·IdR _))
            (D.combine _ _ T.∣ fst r v , sym (homPresℤ· r v (pos p)) ∣₁ (left w)) })
          (a (y L.· L.inv (fst i w)) R.1g (rUnitℤ· C (pos p) ∙ sym
            (pres· (snd d) _ _ ∙ cong (fst d y R.·_) (presinv (snd d) _ ∙ cong R.inv q) ∙ R.·InvR _)))
