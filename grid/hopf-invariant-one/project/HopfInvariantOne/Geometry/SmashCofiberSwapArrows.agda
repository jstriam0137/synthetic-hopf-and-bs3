{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashCofiberSwapArrows where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀comm→∙)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq)
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cone
import HopfInvariantOne.Geometry.PointedCofiberArrowNaturality as Arrow

module At {ℓ : Level} {A A′ B B′ : Pointed ℓ} (f : A →∙ A′) (g : B →∙ B′) where
  v = idfun∙ A ⋀→∙ g
  v′ = idfun∙ A′ ⋀→∙ g
  h = g ⋀→∙ idfun∙ A
  h′ = g ⋀→∙ idfun∙ A′
  p = f ⋀→∙ idfun∙ B
  p′ = f ⋀→∙ idfun∙ B′
  k = idfun∙ B ⋀→∙ f
  k′ = idfun∙ B′ ⋀→∙ f

  module V = Arrow.Construction v v′ p p′ (Grid.smash-square f g)
  module H = Arrow.Construction h h′ k k′ (sym (Grid.smash-square g f))
  module X = Arrow.Construction v h ⋀comm→∙ ⋀comm→∙ (⋀comm-sq (idfun∙ A) g)
  module Y = Arrow.Construction v′ h′ ⋀comm→∙ ⋀comm→∙ (⋀comm-sq (idfun∙ A′) g)

  module Into (Z : Pointed ℓ) (c : Cone.PointedCone h′ Z) where
    yc = Y.precompose Z c
    hc = H.precompose Z c
    left = V.precompose Z yc
    right = X.precompose Z hc

    p₁ = V.codomain Z yc
    p₂ = cong (_∘∙ p′) (Y.codomain Z c)
    p₃ = ∘∙-assoc (c .fst) ⋀comm→∙ p′
    p₄ = cong (c .fst ∘∙_) (⋀comm-sq f (idfun∙ B′))
    p₅ = sym (∘∙-assoc (c .fst) k′ ⋀comm→∙)
    p₆ = cong (_∘∙ ⋀comm→∙) (sym (H.codomain Z c))
    p₇ = sym (X.codomain Z hc)

    codomain : left .fst ≡ right .fst
    codomain = p₁ ∙ p₂ ∙ p₃ ∙ p₄ ∙ p₅ ∙ p₆ ∙ p₇

    module Core (a : typ A) (b : typ B′) where
      u : typ (A ⋀∙ B′)
      u = inr (a , b)
      ev : (A ⋀∙ B′ →∙ Z) → typ Z
      ev w = w .fst u

      private
        join-zero : {T : Type ℓ} {x : T} {l r : x ≡ x} → l ≡ refl → r ≡ refl → l ∙ r ≡ refl
        join-zero l r = cong₂ _∙_ l r ∙ sym (rUnit refl)

      trivial : cong ev codomain ≡ refl
      trivial = cong-∙ ev p₁ (p₂ ∙ p₃ ∙ p₄ ∙ p₅ ∙ p₆ ∙ p₇) ∙ join-zero (V.codomain-at Z yc u)
        (cong-∙ ev p₂ (p₃ ∙ p₄ ∙ p₅ ∙ p₆ ∙ p₇) ∙ join-zero (Y.codomain-at Z c (p′ .fst u))
         (cong-∙ ev p₃ (p₄ ∙ p₅ ∙ p₆ ∙ p₇) ∙ join-zero refl
          (cong-∙ ev p₄ (p₅ ∙ p₆ ∙ p₇) ∙ join-zero refl
           (cong-∙ ev p₅ (p₆ ∙ p₇) ∙ join-zero refl
            (cong-∙ ev p₆ p₇ ∙ join-zero (cong sym (H.codomain-at Z c (inr (b , a))))
              (cong sym (X.codomain-at Z hc u)))))))
