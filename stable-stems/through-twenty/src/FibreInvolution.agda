{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FibreInvolution where

-- A nullhomotopy over a family lifts an involutive loop to the fibre.
-- Normalize the filling at one parameter to preserve the basepoint.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit; lUnit)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Relation.Nullary using (¬_)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (projection)
open import LoopFibreClasses using (module LiftMap)
open import InvolutiveFamily using (forget)

Cycle : {X Y : Type₀} → (X → Y) → X → Type₀
Cycle f x = Σ[ l ∈ x ≡ x ] (l ∙ l ≡ refl) × (¬ (cong f l ≡ refl))

module At {A B C : Pointed₀} (f : B →∙ C) where
  private
    K = Σ[ v ∈ (A →∙ B) ] (f ∘∙ v ≡ const∙ _ _)
    k : K
    k = const∙ _ _ , snd (post∘∙ A f)
    lift-map : K → A →∙ fiber∙ f
    lift-map (v , t) = LiftMap.w f v t
    pr = projection f

    abstract
      based : lift-map k ≡ const∙ _ _
      based = constantPointed≡ _ refl
  Goal = Cycle (pr ∘∙_) (const∙ A (fiber∙ f))

  module From {X : Type₀} (x : X) (g : X → A →∙ B)
    (b : g x ≡ const∙ A B) (h : (z : X) → f ∘∙ g z ≡ const∙ A C) where
    private
      d = cong (f ∘∙_) b ∙ snd k
      v : X → K
      v z = g z , h z ∙ sym (h x) ∙ d
      t : X → A →∙ fiber∙ f
      t z = lift-map (v z)

      abstract
        root : t x ≡ const∙ _ _
        root = cong lift-map (ΣPathP (b ,
          subst (λ u → PathP (λ i → f ∘∙ b i ≡ const∙ _ _) u (snd k))
            (sym (compPathl-cancel (h x) d))
            (λ i → compPath-filler' (cong (f ∘∙_) b) (snd k) (~ i)))) ∙ based

    abstract
      transfer : (l : x ≡ x) → l ∙ l ≡ refl → ¬ (cong g l ≡ refl) → Goal
      transfer l a e = subst (Cycle (pr ∘∙_)) root
        (cong t l , sym (cong-∙ t l l) ∙ cong (cong t) a ,
          λ p → e (forget (λ z → pr ∘∙ t z) g
            (λ z → LiftMap.projects f (g z) (snd (v z))) l p))
