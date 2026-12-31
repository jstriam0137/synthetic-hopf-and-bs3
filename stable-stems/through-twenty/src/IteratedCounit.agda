{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module IteratedCounit where

-- A map out of a k-fold suspension factors through the counit
-- of the k-fold suspension-loop adjunction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import HopfInvariantOne.Geometry.CofiberCounitNaturality using (adjoint-precompose)

Σ⁺ Ω⁺ : ℕ → Pointed₀ → Pointed₀
Σ⁺ zero X = X
Σ⁺ (suc k) X = Susp∙ (typ (Σ⁺ k X))
Ω⁺ zero X = X
Ω⁺ (suc k) X = Ω⁺ k (Ω X)

ε : (k : ℕ) (Y : Pointed₀) → Σ⁺ k (Ω⁺ k Y) →∙ Y
ε zero Y = idfun∙ Y
ε (suc k) Y = Iso.fun ΩSuspAdjointIso (ε k (Ω Y))

abstract
  factor : (k : ℕ) {A Y : Pointed₀} (f : Σ⁺ k A →∙ Y) →
    Σ[ g ∈ (Σ⁺ k A →∙ Σ⁺ k (Ω⁺ k Y)) ] ε k Y ∘∙ g ≡ f
  factor zero f = f , ∘∙-idʳ f
  factor (suc k) {A} {Y} f =
    let i = ΩSuspAdjointIso {A = Σ⁺ k A} {B = Y}
        g = factor k {A} {Ω Y} (Iso.inv i f)
    in suspFun∙ (fst (fst g)) , adjoint-precompose (ε k (Ω Y)) (fst g)
      ∙ cong (Iso.fun i) (snd g) ∙ Iso.sec i f
