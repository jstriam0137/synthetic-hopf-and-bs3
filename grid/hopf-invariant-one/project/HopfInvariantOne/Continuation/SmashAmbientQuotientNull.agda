{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.SmashAmbientQuotientNull where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib)
open import Cubical.HITs.Wedge.Base using (_⋁_; ⋁↪)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.HITs.SmashProduct.Base using (_⋀_)
open import Cubical.Homotopy.HSpace using (HSpace; HSpace-homogeneous)
import HopfInvariantOne.Geometry.CofiberRotation as Rotation

-- A map from a wedge to a coherently unital H-space extends across the
-- product after its marked value is chosen as the unit.
module Extend {ℓ : Level} (A B : Pointed ℓ) {T : Type ℓ} (h : A ⋁ B → T)
  (H : HSpace (T , h (inl (pt A)))) where
  private
    open HSpace H
    x = h (inl (pt A))
    mark = cong h (push tt)
    triangle : (y : T) (p : x ≡ y) → PathP (λ i → μ x y ≡ p i)
      (cong (μ x) (sym p) ∙ μᵣ x) (μₗ y)
    triangle y p = J (λ y p → PathP (λ i → μ x y ≡ p i)
      (cong (μ x) (sym p) ∙ μᵣ x) (μₗ y)) (sym (lUnit _) ∙ sym μₗᵣ) p

  extension : typ A × typ B → T
  extension (a , b) = μ (h (inl a)) (h (inr b))
  restricts : (z : A ⋁ B) → extension (⋁↪ z) ≡ h z
  restricts (inl a) = cong (μ (h (inl a))) (sym mark) ∙ μᵣ _
  restricts (inr b) = μₗ _
  restricts (push tt i) = triangle _ mark i

module At {ℓ : Level} (A B : Pointed ℓ) where
  private
    W = A ⋁ B
    a : W
    a = inl (pt A)
    m : W → Path (Susp W) north south
    m = merid
    module M = Extend A B m
      (HSpace-homogeneous (Path (Susp W) north south , merid a) (isHomogeneousPath (Susp W) (merid a)))
    move : (z : W) → PathP (λ i → Path (Susp W) north (merid z i)) refl (M.extension (⋁↪ z))
    move z = _▷_ {A = λ i → Path (Susp W) north (merid z i)} (λ k j → merid z (k ∧ j)) (sym (M.restricts z))
    module R = Rotation.Rotation {A = W , a} {B = typ A × typ B , (pt A , pt B)} (⋁↪ , refl)

  suspension-null : (x : A ⋀ B) → north ≡ R.to-suspension (inr x)
  suspension-null (inl tt) = refl
  suspension-null (inr z) = M.extension z
  suspension-null (push t i) = move t i

  -- This is a null of the literal outer quotient in the cofiber of the
  -- product-to-smash map. The original chosen meridian is retained.
  null : (x : A ⋀ B) → Path (cofib {B = A ⋀ B} inr) (inr (inl tt)) (inr x)
  null x = cong R.from-suspension (suspension-null x) ∙ R.from-to (inr x)
