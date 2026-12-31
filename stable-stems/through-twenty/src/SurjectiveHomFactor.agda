{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SurjectiveHomFactor where

-- Quotient descent in one direction, as needed for a linear
-- functional on the middle term of an exact cohomology sequence.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open IsGroupHom

module Along {X A B : Group₀} (f : GroupHom X A) (g : GroupHom X B)
  (u : isSurjective f)
  (r : (x : fst X) → isInKer f x → isInKer g x) where
  private
    module X = GroupStr (snd X)
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    Fibre : fst A → Type₀
    Fibre y = Σ[ x ∈ fst X ] fst f x ≡ y

    abstract
      same : (y : fst A) (a b : Fibre y) → fst g (fst a) ≡ fst g (fst b)
      same y (a , p) (b , q) =
        sym (B.·IdR _) ∙ cong (fst g a B.·_) (sym (B.·InvL _))
        ∙ B.·Assoc _ _ _ ∙ cong (B._· fst g b)
          (cong (fst g a B.·_) (sym (presinv (snd g) _))
          ∙ sym (pres· (snd g) a (X.inv b))
          ∙ r _ (pres· (snd f) a (X.inv b)
            ∙ cong₂ A._·_ p (presinv (snd f) b ∙ cong A.inv q) ∙ A.·InvR _))
        ∙ B.·IdL _

    read : fst A → fst B
    read x = T.rec→Set B.is-set {A = Fibre x} (λ h → fst g (fst h)) (same x) (u x)

  abstract
    computes : (x : fst X) → read (fst f x) ≡ fst g x
    computes x = cong (T.rec→Set B.is-set {A = Fibre (fst f x)} (λ h → fst g (fst h)) (same _))
      (T.squash₁ (u _) T.∣ x , refl ∣₁)

    hom : IsGroupHom (snd A) read (snd B)
    hom = makeIsGroupHom λ a b → T.rec2 (B.is-set _ _)
      (λ { (x , p) (y , q) →
        cong read (sym (pres· (snd f) x y ∙ cong₂ A._·_ p q)) ∙ computes _
        ∙ pres· (snd g) x y ∙ cong₂ B._·_ (sym (cong read (sym p) ∙ computes x))
          (sym (cong read (sym q) ∙ computes y)) }) (u a) (u b)

  factor : GroupHom A B
  factor = read , hom

  agrees : (x : fst X) → fst factor (fst f x) ≡ fst g x
  agrees = computes
