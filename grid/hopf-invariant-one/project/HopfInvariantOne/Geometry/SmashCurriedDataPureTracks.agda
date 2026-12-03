{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCurriedDataPureTracks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import HopfInvariantOne.Geometry.SmashMapping as Smash

module At {ℓ : Level} (A B Z : Pointed ℓ) where
  X = A ⋀∙ B
  adjust : Iso (Smash.CurriedData A B Z) (Smash.Data A B Z)
  adjust = Σ-cong-iso-snd λ f → Σ-cong-iso-snd λ l → Σ-cong-iso-snd λ r →
      pathToIso (PathP≡doubleCompPathʳ _ _ _ _
        ∙ cong (l (pt A) ≡_) (sym (compPath≡compPath' (r (pt B)) refl) ∙ sym (rUnit (r (pt B)))))
  c = Smash.curriedRawIso A B Z
  d = Smash.curriedDataIso A B Z

  section-at : (y : Smash.Data A B Z) (a : typ A) (b : typ B)
    → cong (λ w → w .fst a b) (Iso.sec d y) ≡ refl
  section-at y a b = cong-∙ (λ w → w .fst a b)
    (cong (Iso.fun adjust) (Iso.sec c (Iso.inv adjust y))) (Iso.sec adjust y) ∙ sym (rUnit refl)

  retraction-at : (u : A →∙ (B →∙ Z ∙)) (a : typ A) (b : typ B)
    → cong (λ w → w .fst a .fst b) (Iso.ret d u) ≡ refl
  retraction-at u a b = cong-∙ (λ w → w .fst a .fst b)
    (cong (Iso.inv c) (Iso.ret adjust (Iso.fun c u))) (Iso.ret c u) ∙ sym (rUnit refl)
