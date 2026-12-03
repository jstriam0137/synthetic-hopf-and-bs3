{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.FunctionalCofiberOperation where

-- Actual functional operation associated to a cone class, an operation
-- on its representing space, and a nullhomotopy over the bottom space.
-- A non-null operation on the cone is nonconstant on the actual lift to
-- the first fiber. All glue paths and the possible constant loop are kept.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)

module Cone {ℓ : Level} {A B K V : Type ℓ} (f : A → B)
  (z : cofib f → K) (θ : K → V) where
  k₀ = z (inl tt)
  v₀ = θ k₀
  q : B → K
  q b = z (inr b)

  F = fiber q k₀
  lifted : A → F
  lifted a = f a , sym (cong z (push a))

  module Null (H : (b : B) → θ (q b) ≡ v₀) where
    operation : F → v₀ ≡ v₀
    operation (b , h) = sym (cong θ h) ∙ H b

    value : (a : A) → operation (lifted a) ≡ cong (λ x → θ (z x)) (push a) ∙ H (f a)
    value a = refl

    ConstantOnLift = Σ[ t ∈ (v₀ ≡ v₀) ] ((a : A) → operation (lifted a) ≡ t)
    module Constant ((t , constant) : ConstantOnLift) where
      private
        right : (b : B) → θ (q b) ≡ v₀
        right b = H b ∙ sym t
        glue-square : (a : A) → PathP (λ i → v₀ ≡ right (f a) i)
          (cong (λ x → θ (z x)) (push a)) refl
        glue-square a = compPath-filler p (right (f a)) ▷
          (assoc p (H (f a)) (sym t) ∙ cong (_∙ sym t) (constant a) ∙ rCancel t)
          where p = cong (λ x → θ (z x)) (push a)
      cone-null : (c : cofib f) → θ (z c) ≡ v₀
      cone-null (inl tt) = refl
      cone-null (inr b) = right b
      cone-null (push a j) i = glue-square a i j

    detects : ¬ ((c : cofib f) → θ (z c) ≡ v₀) → ¬ ConstantOnLift
    detects nz t = nz (Constant.cone-null t)
