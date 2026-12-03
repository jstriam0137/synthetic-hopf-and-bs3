{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashHomogeneousExt where

-- Detection on pair vertices for smash maps into a homogeneous target.
-- Homogeneity is used twice, after passing to the actual pointed adjoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Pushout.Base using (inr)
import HopfInvariantOne.Geometry.SmashMapping as S

pair-ext : ∀ {ℓ} {A B Z : Pointed ℓ} → isHomogeneous Z
  → (f g : A ⋀∙ B →∙ Z)
  → ((a : typ A) (b : typ B) → f .fst (inr (a , b)) ≡ g .fst (inr (a , b)))
  → f ≡ g
pair-ext {A = A} {B} {Z} h f g vertices = sym (Iso.sec E f)
  ∙ cong (Iso.fun E) (→∙Homogeneous≡ (isHomogeneous→∙ h)
      (funExt λ a → →∙Homogeneous≡ h (funExt (vertices a))))
  ∙ Iso.sec E g
  where E = S.adjunctionIso A B Z
