{-# OPTIONS --safe --cubical --guardedness #-}
module ConePostRestriction where

-- A map annihilating [ΣA,D] reads extensions across B ∪ₐ CA
-- independently of the chosen nullhomotopy. The hypothesis on
-- the bottom maps is only equality of pointed homotopy classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; lCancel; cong-∙)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import HopfInvariantOne.Geometry.CofiberCounit using (nullhomotopy-at-basepoint)
import ConeRecovery
open S using (∣_∣₂)

module Along {A B D E : Pointed₀} (a : A →∙ B) (k : D →∙ E)
  (kill : (w : Susp∙ (typ A) →∙ D) → ∣ k ∘∙ w ∣₂ ≡ ∣ const∙ _ _ ∣₂) where
  private
    module R = ConeRecovery.For a
    module C = R.C

    module Difference (u : B →∙ D) (p q : u ∘∙ a ≡ const∙ _ _) where
      P Q : (x : typ A) → fst u (fst a x) ≡ pt D
      P x i = fst (p i) x
      Q x i = fst (q i) x

      r : (x : typ A) → pt D ≡ pt D
      r x = sym (P x) ∙ Q x

      w : Susp∙ (typ A) →∙ D
      fst w north = pt D
      fst w south = pt D
      fst w (merid x i) = r x i
      snd w = refl

      abstract
        trivial : r (pt A) ≡ refl
        trivial = cong₂ (λ (s t : fst u (fst a (pt A)) ≡ pt D) → sym s ∙ t) (nullhomotopy-at-basepoint (u ∘∙ a) p)
          (nullhomotopy-at-basepoint (u ∘∙ a) q) ∙ lCancel _

        same : k ∘∙ w ≡ const∙ _ _ → (x : typ A) → cong (fst k) (P x) ≡ cong (fst k) (Q x)
        same e x = let h = subst
                         (λ z → cong (fst z) (merid x) ≡ cong (fst z) (merid (pt A)))
                         (sym e) refl
                       b = cong (fst k) (P x)
          in rUnit b ∙ cong (b ∙_) (sym (sym (cong-∙ (fst k) (sym (P x)) (Q x))
            ∙ h ∙ cong (cong (fst k)) trivial))
            ∙ compPathl-cancel b (cong (fst k) (Q x))

        unique : ∣ k ∘∙ C.specified-extension u p ∣₂ ≡ ∣ k ∘∙ C.specified-extension u q ∣₂
        unique = T.rec (S.squash₂ _ _) (λ e → cong ∣_∣₂ (ΣPathP
          ((funExt λ { (inl tt) → refl ; (inr _) → refl ; (push x j) → λ i → same e x i (~ j) }) , refl)))
          (Iso.fun S.PathIdTrunc₀Iso (kill w))

  abstract
    agree : (u v : C.Cofiber →∙ D) → ∣ u ∘∙ C.quotient ∣₂ ≡ ∣ v ∘∙ C.quotient ∣₂ →
      ∣ k ∘∙ u ∣₂ ≡ ∣ k ∘∙ v ∣₂
    agree u v e = T.rec (S.squash₂ _ _) (λ s →
      let f = u ∘∙ C.quotient
          p , b = R.recover u f refl
          q , c = R.recover v f (sym s)
      in cong (λ z → ∣ k ∘∙ z ∣₂) (sym b) ∙ Difference.unique f p q
        ∙ cong (λ z → ∣ k ∘∙ z ∣₂) c)
      (Iso.fun S.PathIdTrunc₀Iso e)
