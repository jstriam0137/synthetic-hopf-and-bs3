{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.LowerOrbit.CharacterComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout.Base as P
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.LowerOrbit.MatchingCocycles as M

private
  variable
    ℓX ℓY ℓJ ℓU ℓV ℓZ : Level

-- Equality detection into a groupoid from the actual based-loop square.
-- Weakly constant path routes are descended using the constructive
-- recursor from propositional truncation into a set, not a choice rule.
module Detection {X : Type ℓX} {Y : Type ℓY}
  (x : X) (connected : isConnected 2 X) (groupoid : isGroupoid Y)
  (f g : X → Y) (base : f x ≡ g x)
  (commute : (p : x ≡ x) → cong f p ∙ base ≡ base ∙ cong g p) where

  route : (y : X) → x ≡ y → f y ≡ g y
  route y p = sym (cong f p) ∙ (base ∙ cong g p)

  routes-agree : (y : X) (p q : x ≡ y) → route y p ≡ route y q
  routes-agree y p = J (λ y p → (q : x ≡ y) → route y p ≡ route y q) at-base p
    where
    at-base : (q : x ≡ x) → route x refl ≡ route x q
    at-base q = sym (lUnit (base ∙ refl)) ∙ sym (rUnit base)
      ∙ sym (compPathl-cancel (sym (cong f q)) base)
      ∙ cong (sym (cong f q) ∙_) (commute q)

  detect : (y : X) → f y ≡ g y
  detect y = PT.rec→Set (groupoid (f y) (g y)) (route y) (routes-agree y)
    (D.inhabited (isConnectedPath 1 connected x y))

-- On a connected overlap, every double-loop-valued discrepancy in a
-- groupoid of loops has a constant extension to the right leg.
comparison : {J : Type ℓJ} {U : Type ℓU} {V : Type ℓV}
  (u : J → U) (v : J → V) (j : J) → isConnected 2 J
  → (Z : Pointed ℓZ) → isGroupoid (typ (Ω Z))
  → (k h : P.Pushout u v → typ (Ω Z))
  → ((x : U) → k (P.inl x) ≡ h (P.inl x))
  → ((y : V) → k (P.inr y) ≡ h (P.inr y))
  → PT.∥ k ≡ h ∥₁
comparison u v j connected Z groupoid k h left right =
  M.OnPushout.comparison u v Z k h left right
    (λ g → PT.∣ ((λ _ → g j) , (λ x →
      PT.rec (groupoid refl refl (g j) (g x)) (cong g)
        (D.inhabited (isConnectedPath 1 connected j x)))) ∣₁)
