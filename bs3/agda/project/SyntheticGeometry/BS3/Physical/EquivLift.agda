{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Physical.EquivLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma

private
  variable ℓX ℓZ ℓY : Level

module Comparison {X : Type ℓX} {Z : Type ℓZ} {Y : Type ℓY}
  (e : X ≃ Z) (f : X → Y) (g : Z → Y) where
  observed : Z → Y
  observed = f ∘ invEq e
  back : (x : X) → observed (e .fst x) ≡ f x
  back x = cong f (retEq e x)
  move : (x : X) (z : Z) → e .fst x ≡ z → f x ≡ observed z
  move x z p = sym (back x) ∙ cong observed p
  lift-comparison : ((z : Z) → observed z ≡ g z) → (x : X) → f x ≡ g (e .fst x)
  lift-comparison h x = sym (back x) ∙ h (e .fst x)

  at-location : (h : (z : Z) → observed z ≡ g z)
    (x : X) (z : Z) (p : e .fst x ≡ z) (k : f x ≡ g z)
    → h z ≡ sym (move x z p) ∙ k
    → lift-comparison h x ∙ cong g p ≡ k
  at-location h x z p k beta =
    sym (assoc (sym (back x)) (h (e .fst x)) (cong g p))
    ∙ cong (sym (back x) ∙_) (sym (Square→compPath (λ i j → h (p i) j)))
    ∙ assoc (sym (back x)) (cong observed p) (h z)
    ∙ cong (move x z p ∙_) beta
    ∙ assoc (move x z p) (sym (move x z p)) k
    ∙ cong (_∙ k) (rCancel (move x z p)) ∙ sym (lUnit k)
