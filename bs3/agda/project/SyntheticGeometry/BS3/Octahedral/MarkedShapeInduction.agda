{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.MarkedShapeInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes

-- The motive includes the actual marked axis and the entire family of
-- sign types. Transport is ordinary univalence; no enumeration is chosen
-- globally from a merely finite chart.
module Marked {ℓQ : Level}
  (Q : (I : Type) → (I → Type) → I → Type ℓQ)
  (base : Q S.Axis (λ _ → Bool) S.x₀) where

  labels : (L : S.Axis → Type) → ((j : S.Axis) → L j ≃ Bool) → Q S.Axis L S.x₀
  labels L k = subst (λ L → Q S.Axis L S.x₀) (sym (funExt λ j → ua (k j))) base

  normalized : {I : Type} (e : I ≃ S.Axis) (i : I) → fst e i ≡ S.x₀
    → (L : I → Type) → ((j : I) → L j ≃ Bool) → Q I L i
  normalized = EquivJ
    (λ I e → (i : I) → fst e i ≡ S.x₀ → (L : I → Type) → ((j : I) → L j ≃ Bool) → Q I L i)
    (λ i p L k → subst (Q S.Axis L) (sym p) (labels L k))

  from-shape : {I : Type} (e : I ≃ S.Axis) (L : I → Type)
    → ((j : I) → L j ≃ Bool) → (i : I) → Q I L i
  from-shape e L k i = normalized (compEquiv e (swap-equiv (fst e i))) i
    (swap-chosen (fst e i)) L k

  merely : ((I : Type) (L : I → Type) (i : I) → isProp (Q I L i))
    → {I : Type} (L : I → Type) → PT.∥ I ≃ S.Axis ∥₁
    → ((i : I) → PT.∥ L i ≃ Bool ∥₁) → (i : I) → Q I L i
  merely prop {I} L shapes signs i = PT.rec (prop I L i)
    (λ e → PT.rec (prop I L i) (λ k → from-shape e L k i)
      (joint-labels L shapes signs)) shapes
