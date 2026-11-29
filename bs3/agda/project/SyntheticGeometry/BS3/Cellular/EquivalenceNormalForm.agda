{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Cellular.EquivalenceNormalForm where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma

abstract
  from-normal-form : {ℓA ℓB ℓX : Level} {A : Type ℓA} {B : Type ℓB} {X : Type ℓX}
    (f : A → B) (domain : X ≃ A) (normal : X ≃ B)
    → ((x : X) → f (fst domain x) ≡ fst normal x) → isEquiv f
  from-normal-form f domain normal natural = rCancelIsEquiv f (fst domain)
    (subst isEquiv (sym (funExt natural)) (snd normal)) (snd domain)
