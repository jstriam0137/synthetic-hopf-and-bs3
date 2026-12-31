{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module HighParameterObservation where

-- An arbitrary family of low observations over the unchanged base.
-- Once the parameter is 61-connected, this includes a choice of
-- nullhomotopy in degree 60.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Truncation as Tr

module At (X Y Z : Pointed₀) (p : typ Y → typ X) (c : isConnected 61 (typ Z))
    (f : typ Y → typ Z → typ Y)
    (id₀ : (y : typ Y) → f y (pt Z) ≡ y)
    (over : (y : typ Y) (z : typ Z) → p (f y z) ≡ p y)
    (unit : (y : typ Y) → over y (pt Z) ≡ cong p (id₀ y)) where
  module Given (L : typ X → Type) (level : (x : typ X) → isOfHLevel 61 (L x))
    (v : (y : typ Y) → L (p y)) where
    abstract
      value : (y : typ Y) (z : typ Z) → subst L (over y z) (v (f y z)) ≡ v y
      value y z = cong (Tr.rec (level (p y)) (λ a → subst L (over y a) (v (f y a))))
        (isContr→isProp c Tr.∣ z ∣ₕ Tr.∣ pt Z ∣ₕ)
        ∙ cong (λ h → subst L h (v (f y (pt Z)))) (unit y)
        ∙ fromPathP (cong v (id₀ y))
