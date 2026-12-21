{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesDifferential where

-- Evaluate H on a desuspension. The value is independent of every
-- choice whenever the suspension kernel has zero James invariant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; isInIm; isInKer; isInjective; isSurjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

module Along {A B C : Group₀} (E : GroupHom A B) (H : GroupHom A C)
  (killed : (x : fst A) → isInKer E x → isInKer H x) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)

    constant : (x y : fst A) → fst E x ≡ fst E y → fst H x ≡ fst H y
    constant x y p = sym (Z.·IdR _) ∙ cong (fst H x Z.·_) (sym (Z.·InvL _))
      ∙ Z.·Assoc _ _ _ ∙ cong (Z._· fst H y)
        (cong (fst H x Z.·_) (sym (presinv (snd H) y)) ∙ sym (pres· (snd H) x _)
        ∙ killed (x X.· X.inv y) (pres· (snd E) x _ ∙ cong₂ Y._·_ p (presinv (snd E) y)
          ∙ Y.·InvR _)) ∙ Z.·IdL _

    Value : fst B → Type₀
    Value b = Σ[ c ∈ fst C ] T.∥ Σ[ x ∈ fst A ] (fst E x ≡ b) × (fst H x ≡ c) ∥₁

    unique : (b : fst B) → isProp (Value b)
    unique b (c , p) (d , q) = Σ≡Prop (λ _ → T.squash₁)
      (T.rec2 (Z.is-set _ _) (λ { (x , e , h) (y , f , k) →
        sym h ∙ constant x y (e ∙ sym f) ∙ k }) p q)

    evaluate : (b : fst B) → isInIm E b → Value b
    evaluate b = T.rec (unique b) λ { (x , e) → fst H x , T.∣ x , e , refl ∣₁ }

  read : (b : fst B) → isInIm E b → fst C
  read b p = fst (evaluate b p)

  abstract
    computes : (b : fst B) (p : isInIm E b) (x : fst A) → fst E x ≡ b → read b p ≡ fst H x
    computes b p x e = cong fst (unique b (evaluate b p) (fst H x , T.∣ x , e , refl ∣₁))

  module Onto (onto : isSurjective E) where
    hom : GroupHom B C
    fst hom b = read b (onto b)
    pres· (snd hom) a b = T.rec2 (Z.is-set _ _) (λ { (x , p) (y , q) →
      computes _ (onto _) (x X.· y) (pres· (snd E) x y ∙ cong₂ Y._·_ p q)
        ∙ pres· (snd H) x y ∙ cong₂ Z._·_
          (sym (computes a (onto a) x p)) (sym (computes b (onto b) y q)) })
      (onto a) (onto b)

    pres1 (snd hom) = computes _ (onto _) X.1g (pres1 (snd E)) ∙ pres1 (snd H)
    presinv (snd hom) b = T.rec (Z.is-set _ _) (λ { (x , p) →
      computes _ (onto _) (X.inv x) (presinv (snd E) x ∙ cong Y.inv p)
      ∙ presinv (snd H) x ∙ cong Z.inv (sym (computes b (onto b) x p)) }) (onto b)

    triangle : (x : fst A) → fst hom (fst E x) ≡ fst H x
    triangle x = computes _ (onto _) x refl

module Mono {A B : Group₀} (E : GroupHom A B) (mono : isInjective E) where
  unique : (b : fst B) → isProp (fiber (fst E) b)
  unique b (x , p) (y , q) = Σ≡Prop (λ _ → GroupStr.is-set (snd B) _ _)
    (isInjective→isMono E mono {x} {y} (p ∙ sym q))

  liftOnce : (b : fst B) → isInIm E b → fiber (fst E) b
  liftOnce b = T.rec (unique b) (λ v → v)
