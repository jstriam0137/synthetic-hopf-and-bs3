{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CellPowers where

-- Propagate a period for maps into ΩS³ across a cell. The factors
-- stay separate until the last step, so no large power is expanded.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.ProjectiveThree using (power-times)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.CellCollapse using (collapse)

Vanishes : {X : Type₀} → (X → L) → Type₀
Vanishes {X} f = T.∥ ((x : X) → f x ≡ refl) ∥₁

Period : ℕ → Type₀ → Type₀
Period d X = (f : X → L) → Vanishes (power d ∘ f)

module Cell {A X : Type₀} (a : A → X) where
  private
    module Given (f : P.cofib a → L) (p : (x : X) → f (P.inr x) ≡ refl) where
      out : Susp A → L
      out north = f (P.inl tt)
      out south = refl
      out (merid x i) = (cong f (P.push x) ∙ p (a x)) i

      edge : (x : P.cofib a) → f x ≡ out (collapse x)
      edge (P.inl _) = refl
      edge (P.inr x) = p x
      edge (P.push x i) j = compPath-filler (cong f (P.push x)) (p (a x)) j i

  abstract
    factor : (f : P.cofib a → L) → Vanishes (f ∘ P.inr) →
      T.∥ Σ[ h ∈ (Susp A → L) ] ((x : P.cofib a) → f x ≡ h (collapse x)) ∥₁
    factor f = T.map (λ p → Given.out f p , Given.edge f p)

abstract
  sphere : (n d : ℕ) → Exponent d (π'Gr (suc n) (S₊∙ 3)) → Period d (S₊ (suc n))
  sphere n d e f = Sphere.to-null n f d (e _)

  step : {X : Type₀} (n d k : ℕ) (a : S₊ (suc n) → X) →
    Period d X → Exponent k (π'Gr (suc (suc n)) (S₊∙ 3)) → Period (k · d) (P.cofib a)
  step n d k a low high f = T.rec T.squash₁ (λ { (h , path) →
    T.map (λ p x → sym (power-times k d (f x)) ∙ cong (power k) (path x) ∙ p (collapse x))
      (sphere (suc n) k high h) }) (Cell.factor a (power d ∘ f) (low (f ∘ P.inr)))
