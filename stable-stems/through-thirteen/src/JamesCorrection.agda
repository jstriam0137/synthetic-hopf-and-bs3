{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesCorrection where

-- Subtract a class with the same invariant and zero stabilized
-- image. The corrected element lies in the preceding stage.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as T
open IsGroupHom

module At {A B C : Group₀} (H : GroupHom A B) (f : GroupHom A C) (q : fst B)
  (realize : T.∥ Σ[ u ∈ fst A ] (fst H u ≡ q) × isInKer f u ∥₁) where
  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)

  abstract
    correct : (a : fst A) → T.∥ (isInKer H a) ⊎ (fst H a ≡ q) ∥₁ →
      T.∥ Σ[ b ∈ fst A ] (isInKer H b) × (fst f b ≡ fst f a) ∥₁
    correct a = T.rec T.squash₁ λ { (inl z) → T.∣ a , z , refl ∣₁
      ; (inr z) → T.map (λ { (v , t , k) → a X.· X.inv v ,
        (pres· (snd H) a (X.inv v) ∙ cong₂ Y._·_ z (presinv (snd H) v ∙ cong Y.inv t) ∙ Y.·InvR q) ,
        pres· (snd f) a (X.inv v) ∙ cong (fst f a Z.·_)
          (presinv (snd f) v ∙ cong Z.inv k ∙ GroupTheory.inv1g C) ∙ Z.·IdR _ }) realize }

  module Via {D : Group₀} (i : GroupHom D A)
    (lift-zero : (a : fst A) → isInKer H a → isInIm i a) where
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
    abstract
      lift-value : (a : fst A) → T.∥ (isInKer H a) ⊎ (fst H a ≡ q) ∥₁ →
        isInIm (compGroupHom i f) (fst f a)
      lift-value a c = T.rec T.squash₁ (λ { (b , z , t) → T.map
        (λ { (u , e) → u , cong (fst f) e ∙ t }) (lift-zero b z) }) (correct a c)
