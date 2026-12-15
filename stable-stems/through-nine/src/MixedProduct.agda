{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedProduct where

-- For the product X × S² the relevant even degrees each receive
-- just one summand. Work with the inclusion of that summand. This
-- keeps both comparison formulas definitional on representatives.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv; isSurjection)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import OddJames as J
import FiveVanish

module On (X : Type₀) (A : AbGroup ℓ-zero) (m : ℕ) where
  private
    Y = EM∙ A m
    B = S₊∙ 2
    P = X → S₊ 2 → EM A m

  include : (X → EM A m) → P
  include f x _ = f x

  forget : (X → B →∙ Y) → P
  forget f x = fst (f x)

  private
    value : P → X → EM A m
    value f x = f x (pt B)

    reconstruct : isContr S.∥ (X → B →∙ Y) ∥₂ → (f : P) → S.∣ include (value f) ∣₂ ≡ S.∣ f ∣₂
    reconstruct c f = cong (S.map project) (isContr→isProp c' S.∣ constant ∣₂ S.∣ given ∣₂)
      where
      Y' : X → Pointed₀
      Y' x = typ Y , value f x
      Q = (x : X) → B →∙ Y' x
      constant given : Q
      constant x = const∙ _ _
      given x = f x , refl
      project : Q → P
      project g x = fst (g x)
      c' : isContr S.∥ Q ∥₂
      c' = subst (λ Z → isContr S.∥ Z ∥₂)
        (λ i → (x : X) → B →∙ isHomogeneousEM {G = A} m (value f x) i) c

    mono : (u v : S.∥ (X → B →∙ Y) ∥₂) → S.map forget u ≡ S.map forget v → u ≡ v
    mono = S.elim2 (λ _ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
      λ u v e → Iso.inv S.PathIdTrunc₀Iso
        (T.map (λ p → funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} m) (funExt⁻ p x))
          (Iso.fun S.PathIdTrunc₀Iso e))

    onto : isContr S.∥ (X → EM A m) ∥₂ → isSurjection (S.map forget)
    onto c = S.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ p → S.∣ (λ x → f x , funExt⁻ p x) ∣₂ , refl)
        (Iso.fun S.PathIdTrunc₀Iso
          (isContr→isProp c S.∣ value f ∣₂ S.∣ (λ _ → pt Y) ∣₂))

  abstract
    pure : isContr S.∥ (X → B →∙ Y) ∥₂ → isEquiv (S.map include)
    pure c = isoToIsEquiv (iso (S.map include) (S.map value)
      (S.elim (λ _ → S.isSetPathImplicit) (reconstruct c))
      (S.elim (λ _ → S.isSetPathImplicit) (λ _ → refl)))

    mixed : isContr S.∥ (X → EM A m) ∥₂ → isEquiv (S.map forget)
    mixed c = isEmbedding×isSurjection→isEquiv
      (injEmbedding S.squash₂ (λ {u} {v} → mono u v) , onto c)

module Five (A : AbGroup ℓ-zero) where
  private
    V = typ (Ω (S₊∙ 5))
    module W = J.On A
    module F = FiveVanish.On A

  abstract
    pure₄ : isEquiv (S.map (On.include V A 4))
    pure₄ = On.pure V A 4 (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (W.sphere 2 2)) (F.degree 0))

    pure₈ : isEquiv (S.map (On.include V A 8))
    pure₈ = On.pure V A 8 (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (W.sphere 2 6)) (F.degree 1))

    mixed₆ : isEquiv (S.map (On.forget V A 6))
    mixed₆ = On.mixed V A 6 (F.degree 1)

    mixed₁₀ : isEquiv (S.map (On.forget V A 10))
    mixed₁₀ = On.mixed V A 10 (F.degree 2)
