{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module InducedTransfer where

-- A given map k lands in im d. A homomorphism f out of the
-- domain of d descends along d and pulls back along k as soon
-- as ker d is contained in ker f. No choice of lifts is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open IsGroupHom

module Along {A B C Z : Group₀} (d : GroupHom A B) (k : GroupHom C B) (f : GroupHom A Z)
    (kills : (x : fst A) → isInKer d x → isInKer f x)
    (lifts : (x : fst C) → isInIm d (fst k x)) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module U = GroupStr (snd C)
    module Q = GroupStr (snd Z)
    Value : fst C → Type₀
    Value x = Σ[ z ∈ fst Z ] T.∥ Σ[ a ∈ fst A ] (fst d a ≡ fst k x) × (fst f a ≡ z) ∥₁

    abstract
      single : (x : fst C) → isProp (Value x)
      single x (z , p) (w , q) = Σ≡Prop (λ _ → T.squash₁) (T.rec2 (Q.is-set _ _)
        (λ { (a , t , r) (b , s , u) → sym r ∙ sym (Q.·IdR _) ∙ cong (fst f a Q.·_) (sym (Q.·InvL (fst f b)))
          ∙ Q.·Assoc _ _ _ ∙ cong (Q._· fst f b)
            (cong (fst f a Q.·_) (sym (presinv (snd f) b)) ∙ sym (pres· (snd f) _ _)
              ∙ kills (a X.· X.inv b) (pres· (snd d) _ _
                ∙ cong₂ Y._·_ (t ∙ sym s) (presinv (snd d) b) ∙ Y.·InvR _))
          ∙ Q.·IdL _ ∙ u }) p q)

      result : (x : fst C) → Value x
      result x = T.rec (single x) (λ { (a , p) → fst f a , T.∣ a , p , refl ∣₁ }) (lifts x)

      agree : (x : fst C) (a : fst A) → fst d a ≡ fst k x → fst (result x) ≡ fst f a
      agree x a p = cong fst (single x (result x) (fst f a , T.∣ a , p , refl ∣₁))

      product : (x y : fst C) → fst (result (x U.· y)) ≡ fst (result x) Q.· fst (result y)
      product x y = T.rec2 (Q.is-set _ _) (λ { (a , p) (b , q) →
        agree _ (a X.· b) (pres· (snd d) _ _ ∙ cong₂ Y._·_ p q ∙ sym (pres· (snd k) _ _))
        ∙ pres· (snd f) _ _ ∙ sym (cong₂ Q._·_ (agree x a p) (agree y b q)) }) (lifts x) (lifts y)

  map : GroupHom C Z
  map = (λ x → fst (result x)) , makeIsGroupHom product

  abstract
    value : (x : fst C) (a : fst A) → fst d a ≡ fst k x → fst map x ≡ fst f a
    value = agree
