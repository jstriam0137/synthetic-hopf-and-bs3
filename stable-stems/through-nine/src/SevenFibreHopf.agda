{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenFibreHopf where

-- Adjunction conventions for the Hopf homomorphism in every degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMapπ'Hom; botᵣ; botᵣ⁻; botᵣIso; hom-botᵣ)
open import Cubical.Algebra.Group.Morphisms using (GroupIso; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (GroupIso→GroupHom; invGroupIso; compGroupHom; makeIsGroupHom)

James = Ω (S₊∙ 7) →∙ Ω (S₊∙ 13)
E₆ = suspMapπ'Hom {A = S₊∙ 6} 14

module Adj (X : Pointed₀) (n : ℕ) where
  Y = Susp∙ (typ X)
  adj : GroupIso (π'Gr n (Ω Y)) (π'Gr (suc n) Y)
  fst adj = ST.setTruncIso (botᵣIso {A = X} (suc n))
  snd adj = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
    λ f g → cong ST.∣_∣₂ (hom-botᵣ {A = X} n f g))
  up = GroupIso→GroupHom adj
  down = GroupIso→GroupHom (invGroupIso adj)

module Source = Adj (S₊∙ 6)
module Target = Adj (S₊∙ 12)

H : James → (n : ℕ) → GroupHom (π'Gr (suc n) (S₊∙ 7)) (π'Gr (suc n) (S₊∙ 13))
H h n = compGroupHom (Source.down n) (compGroupHom (π'∘∙Hom n h) (Target.up n))

H-map : (h : James) (n : ℕ) (u : S₊∙ (suc (suc n)) →∙ S₊∙ 7) →
  fst (H h n) ST.∣ u ∣₂ ≡
  ST.∣ botᵣ {A = S₊∙ 12} (suc n) (h ∘∙ botᵣ⁻ {A = S₊∙ 6} (suc n) u) ∣₂
H-map h n u = refl
