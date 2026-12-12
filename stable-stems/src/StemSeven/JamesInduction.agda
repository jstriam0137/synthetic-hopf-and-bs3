{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesInduction where

-- Cohomological induction on all James words. First apply the
-- cohomological step to the total space of the equalizer. Then
-- use homogeneity to impose the base-letter coherence.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.James.Base as J
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (isHomogeneousKn)

module On (X : Pointed₀) (n : ℕ) (f g : J.James X → coHomK n) where
  W = J.James X

  private
    K = coHomK n
    P : W → Type₀
    P w = f w ≡ g w

    Step = (w : W) → P w → (x : typ X) → P (x J.∷ w)

    module Correct (raw : Step) where
      fix : (w : W) (p : P w) → PathP (λ i → X →∙ (K , p i))
        ((λ x → f (x J.∷ w)) , sym (cong f (J.unit w)))
        ((λ x → g (x J.∷ w)) , sym (cong g (J.unit w)))
      fix w p = →∙HomogeneousPathP {A∙ = X} {A∙' = X}
        {f∙ = (λ x → f (x J.∷ w)) , sym (cong f (J.unit w))}
        {g∙ = (λ x → g (x J.∷ w)) , sym (cong g (J.unit w))}
        refl (λ i → K , p i) (λ z → sym (isHomogeneousKn n (g w)) ∙ isHomogeneousKn n z)
        (funExt (raw w p))

      go : P J.[] → (w : W) → P w
      go e J.[] = e
      go e (x J.∷ w) i = fst (fix w (go e w) i) x
      go e (J.unit w j) i = snd (fix w (go e w) i) (~ j)

  Law : {A : Type₀} → (A → W) → Type₀
  Law {A} v = Path (coHom n A) ST.∣ (λ a → f (v a)) ∣₂ ST.∣ (λ a → g (v a)) ∣₂

  private A₀ = typ X × (Σ[ w ∈ W ] P w)
  abstract
    induction : f J.[] ≡ g J.[] →
      ({A : Type₀} (x : A → typ X) (v : A → W) → Law v → Law (λ t → x t J.∷ v t)) →
      ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
    induction e step = Iso.inv ST.PathIdTrunc₀Iso (PT.map build
      (Iso.fun ST.PathIdTrunc₀Iso (step {A = A₀} fst (λ t → fst (snd t))
        (cong ST.∣_∣₂ (funExt λ t → snd (snd t))))))
      where
      build : (λ (t : A₀) → f (fst t J.∷ fst (snd t))) ≡
        (λ t → g (fst t J.∷ fst (snd t))) → f ≡ g
      build p = funExt (Correct.go (λ w q x → funExt⁻ p (x , w , q)) e)
