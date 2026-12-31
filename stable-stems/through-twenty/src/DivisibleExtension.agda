{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DivisibleExtension where

-- For A → B → C → D → E exact, divisibility of A and C
-- passes to B if D → E is injective on the relevant torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import MultipleLift using (Divides)
open import RelativeMultiple using (Divisible)
open import ThreeByThree using (Reflects)
open IsGroupHom

module At (m : ℕ) {A B C D E : Group₀} (i : GroupHom A B) (d : GroupHom B C)
  (j : GroupHom C D) (f : GroupHom D E) (comm : Comm B)
  (ker : (x : fst B) → isInKer d x → isInIm i x)
  (zero : (x : fst C) → isInIm d x → isInKer j x)
  (exact : (x : fst C) → isInKer j x → isInIm d x)
  (last : (x : fst D) → isInIm j x → isInKer f x) where
  private
    module V = GroupStr (snd B)
    module W = GroupStr (snd C)
    scale = Torsion.scale B comm m

  abstract
    divide : Divisible m A → Divisible m C → Reflects m f → Divisible m B
    divide left right detect x = T.rec T.squash₁ (λ { (z , p) → T.rec T.squash₁
      (λ { (v , q) → adjust v (homPresℤ· d v (pos m) ∙ cong (pos m ℤ[ C ]·_) q ∙ p) })
      (exact z (detect _ (sym (homPresℤ· j z (pos m)) ∙ cong (fst j) p
         ∙ zero _ T.∣ x , refl ∣₁) (last _ T.∣ z , refl ∣₁))) }) (right (fst d x))
      where
      adjust : (v : fst B) → fst d (fst scale v) ≡ fst d x →
        T.∥ Σ[ t ∈ fst B ] fst scale t ≡ x ∥₁
      adjust v q = T.rec T.squash₁ (λ { (w , e) → T.map
        (λ { (u , r) → fst i u V.· v , pres· (snd scale) _ _
          ∙ cong (V._· fst scale v) (sym (homPresℤ· i u (pos m)) ∙ cong (fst i) r ∙ e)
          ∙ sym (V.·Assoc _ _ _) ∙ cong (x V.·_) (V.·InvL _) ∙ V.·IdR _ }) (left w) })
        (ker (x V.· V.inv (fst scale v)) (pres· (snd d) _ _
          ∙ cong (fst d x W.·_) (presinv (snd d) _ ∙ cong W.inv q) ∙ W.·InvR _))

module _ (m : ℕ) {A B : Group₀} (f : GroupHom A B) (onto : isSurjective f) where
  abstract
    quotient : Divisible m A → Divisible m B
    quotient a y = T.rec T.squash₁ (λ { (v , q) → T.map
      (λ { (u , r) → fst f u , sym (homPresℤ· f u (pos m)) ∙ cong (fst f) r ∙ q }) (a v) }) (onto y)

module _ (m : ℕ) {A B C : Group₀} (f : GroupHom A B) (g : GroupHom B C) where
  abstract
    reflect : Divides m f → Reflects m (compGroupHom f g) → Reflects m g
    reflect div a y t e = T.rec (GroupStr.is-set (snd B) _ _) (λ { (v , r , q) → sym q
      ∙ cong (fst f) (a v r (cong (fst g) q ∙ e)) ∙ pres1 (snd f) })
      (div _ y (t ∙ sym (pres1 (snd f))))
