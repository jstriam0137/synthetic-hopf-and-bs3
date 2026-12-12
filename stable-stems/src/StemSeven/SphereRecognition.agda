{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SphereRecognition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToIsEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂; PathIdTrunc₀Iso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base

module On (n : ℕ) where
  S = S₊∙ (suc n)
  P = π'Gr n S
  identity = ∣ idfun∙ S ∣₂

  -- A self-map which acts invertibly on the group of self-maps has a
  -- two-sided pointed homotopy inverse. The eliminations are into isEquiv.
  private
    module Self (u : S →∙ S) (eu : isEquiv (fst (π'∘∙Hom n u))) where
      e : fst P ≃ fst P
      e = fst (π'∘∙Hom n u) , eu
      Q = isEquiv (fst u)
      prop = isPropIsEquiv (fst u)

      right : (v : S →∙ S) → u ∘∙ v ≡ idfun∙ S → Q
      right v p = PT.rec prop
        (λ q → isoToIsEquiv (iso (fst u) (fst v) (funExt⁻ (cong fst p)) (funExt⁻ (cong fst q))))
        (Iso.fun PathIdTrunc₀Iso left)
        where
        assoc : u ∘∙ (v ∘∙ u) ≡ u ∘∙ idfun∙ S
        assoc = sym (∘∙-assoc u v u) ∙ cong (_∘∙ u) p ∙ ∘∙-idʳ u ∙ sym (∘∙-idˡ u)
        left : ∣ v ∘∙ u ∣₂ ≡ identity
        left = sym (retEq e ∣ v ∘∙ u ∣₂)
          ∙ cong (invEq e) (cong ∣_∣₂ assoc) ∙ retEq e identity

      choose : (v : fst P) → fst e v ≡ identity → Q
      choose = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → prop)))
        (λ v p → PT.rec prop (right v) (Iso.fun PathIdTrunc₀Iso p))

      result : Q
      result = choose (invEq e identity) (secEq e identity)

    Test : Pointed₀ → Type₀
    Test A = (u : S →∙ A) → isEquiv (fst (π'∘∙Hom n u)) → isEquiv (fst u)

    test : (A : Pointed₀) → A ≃∙ S → Test A
    test A e = subst Test (sym (ua∙ {A = A} {B = S} (fst e) (snd e))) Self.result

  abstract
    recognizes : (A : Pointed₀) (u : S →∙ A)
      → PT.∥ A ≃∙ S ∥₁ → isEquiv (fst (π'∘∙Hom n u)) → isEquiv (fst u)
    recognizes A u chart eu = PT.rec (isPropIsEquiv (fst u))
      (λ e → test A e u eu) chart
