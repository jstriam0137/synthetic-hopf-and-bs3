{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.TorsorInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Properties using (·GroupAutomorphismR)
open import SyntheticGeometry.BS3.TorsorCoordinates

module Facts {ℓ : Level} (G : Group ℓ) where
  open GroupStr (snd G)
  module T = Torsors G

  inhabited : (U : T.Torsor) → PT.∥ T.carrier U ∥₁
  inhabited U = PT.map (λ p → subst T.carrier p 1g) (T.path-from-origin U)

  orbit : (U : T.Torsor) → T.carrier U → fst G → T.carrier U
  orbit U x g = T.operation U g x

  abstract
    orbit-is-equiv : (U : T.Torsor) (x : T.carrier U) → isEquiv (orbit U x)
    orbit-is-equiv U = PT.rec (isPropΠ (λ x → isPropIsEquiv (orbit U x)))
      (λ p → subst (λ U → (x : T.carrier U) → isEquiv (orbit U x)) p
        (λ x → snd (isoToEquiv (·GroupAutomorphismR G x)))) (T.path-from-origin U)

  orbit-equiv : (U : T.Torsor) (x : T.carrier U) → fst G ≃ T.carrier U
  orbit-equiv U x = orbit U x , orbit-is-equiv U x

  displacement : (U : T.Torsor) → T.carrier U → T.carrier U → fst G
  displacement U x y = invEq (orbit-equiv U x) y

  reaches : (U : T.Torsor) (x y : T.carrier U)
    → T.operation U (displacement U x y) x ≡ y
  reaches U x y = secEq (orbit-equiv U x) y

  module Evaluation {ℓA : Level} {A : Type ℓA} (set-A : isSet A)
    (act : fst G → A → A) (unit : (x : A) → act 1g x ≡ x)
    (product : (g h : fst G) (x : A) → act (g · h) x ≡ act g (act h x)) where
    module E = T.CoordinatesEquivalence set-A act unit product

    action-equiv : (g : fst G) → A ≃ A
    action-equiv g = isoToEquiv (iso (act g) (act (inv g))
      (λ x → sym (product g (inv g) x) ∙ cong (λ h → act h x) (·InvR g) ∙ unit x)
      (λ x → sym (product (inv g) g x) ∙ cong (λ h → act h x) (·InvL g) ∙ unit x))

    evaluate : (U : T.Torsor) (x : T.carrier U) → T.Coordinates act U → A
    evaluate U x f = fst f x

    abstract
      origin-is-equiv : (x : T.carrier T.origin) → isEquiv (evaluate T.origin x)
      origin-is-equiv x = subst isEquiv (funExt λ f →
          sym (snd f x 1g) ∙ cong (fst f) (·IdR x))
        (snd (compEquiv E.coordinate-equiv (action-equiv x)))

      evaluate-is-equiv : (U : T.Torsor) (x : T.carrier U) → isEquiv (evaluate U x)
      evaluate-is-equiv U = PT.rec (isPropΠ λ x → isPropIsEquiv (evaluate U x))
        (λ p → subst (λ U → (x : T.carrier U) → isEquiv (evaluate U x)) p origin-is-equiv)
        (T.path-from-origin U)

    evaluation-equiv : (U : T.Torsor) (x : T.carrier U) → T.Coordinates act U ≃ A
    evaluation-equiv U x = evaluate U x , evaluate-is-equiv U x

  module Constant {ℓA : Level} {A : Type ℓA} (set-A : isSet A) (U : T.Torsor)
    (f : T.carrier U → A) (constant : (x y : T.carrier U) → f x ≡ f y) where

    Value : Type (ℓ-max ℓ ℓA)
    Value = Σ[ a ∈ A ] ((x : T.carrier U) → f x ≡ a)

    value-prop : isProp Value
    value-prop (a , p) (b , q) = Σ≡Prop (λ a → isPropΠ λ x → set-A (f x) a)
      (PT.rec (set-A a b) (λ x → sym (p x) ∙ q x) (inhabited U))

    chosen : Value
    chosen = PT.rec value-prop (λ x → f x , (λ y → constant y x)) (inhabited U)

    value : A
    value = fst chosen

    readback : (x : T.carrier U) → f x ≡ value
    readback = snd chosen
