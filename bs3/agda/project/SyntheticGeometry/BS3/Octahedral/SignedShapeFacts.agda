{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.SignedShapeFacts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; _≟_)
open import Cubical.Data.Sigma
import Cubical.Data.Sum as Sum
open import Cubical.Relation.Nullary
open import Cubical.Relation.Nullary.HLevels using (isPropDiscrete)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
open import SyntheticGeometry.BS3.Octahedral.RotationCoordinates

two-discrete : {ℓ : Level} {A : Type ℓ} → PT.∥ A ≃ Bool ∥₁ → Discrete A
two-discrete = PT.rec isPropDiscrete (λ e → EquivPresDiscrete (invEquiv e) _≟_)

two-set : {ℓ : Level} {A : Type ℓ} → PT.∥ A ≃ Bool ∥₁ → isSet A
two-set h = Discrete→isSet (two-discrete h)

vertices-set : {ℓ : Level} {A : Type ℓ} {L : A → Type ℓ}
  → isSet A → ((i : A) → isSet (L i)) → isSet (S.Incidence.Vertex A L)
vertices-set set-A set-L = Sum.isSet⊎ (isSetΣ set-A set-L)
  (Sum.isSet⊎ (isSetΣ set-A (λ m → isSetΠ (λ j → set-L (fst j)))) (isSetΠ set-L))

torsor-shape : (U : Base) → PT.∥ Axes U ≃ S.Axis ∥₁
torsor-shape U = PT.map (λ e → compEquiv e axis-flags-equiv) (axes-locally U)
