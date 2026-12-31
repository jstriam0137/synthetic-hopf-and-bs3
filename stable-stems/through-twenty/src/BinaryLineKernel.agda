{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryLineKernel where

-- A homomorphism nonzero on x has trivial kernel on the binary line spanned by x.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import BinaryFrames using (Two)
open import BinarySubspace using (Subspace; has; prop; base; add)
open IsGroupHom

module At (V : AbGroup ℓ-zero) (two : Two V) (x : fst V) where
  private module A = AbGroupStr (snd V)

  line : Subspace V
  has line y = T.∥ (y ≡ A.0g) ⊎ (y ≡ x) ∥₁
  prop line y = T.squash₁
  base line = T.∣ inl refl ∣₁
  add line y z = T.rec2 T.squash₁ λ where
    (inl p) (inl q) → T.∣ inl (cong₂ A._+_ p q ∙ A.+IdL _) ∣₁
    (inl p) (inr q) → T.∣ inr (cong₂ A._+_ p q ∙ A.+IdL _) ∣₁
    (inr p) (inl q) → T.∣ inr (cong₂ A._+_ p q ∙ A.+IdR _) ∣₁
    (inr p) (inr q) → T.∣ inl (cong₂ A._+_ p q ∙ two x) ∣₁

  on : has line x
  on = T.∣ inr refl ∣₁

  abstract
    detects : {Y : AbGroup ℓ-zero} (f : AbGroupHom V Y) → ¬ isInKer f x →
      (y : fst V) → has line y → isInKer f y → y ≡ A.0g
    detects f nz y e p = T.rec (A.is-set _ _) (λ where
      (inl q) → q
      (inr q) → Empty.rec (nz (cong (fst f) (sym q) ∙ p))) e
