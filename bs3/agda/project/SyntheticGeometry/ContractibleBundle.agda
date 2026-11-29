{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.ContractibleBundle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma.Properties

private
  variable
    ℓ ℓ' : Level

-- The boundary map is actual transport in the given family.  In
-- particular, an abstract equivalence of the two types is not substituted
-- for the transport action used by subsequent geometry.
module _ {B : Type ℓ} (P : B → Type ℓ') (b₀ : B) (p₀ : P b₀) where

  boundary : (b₀ ≡ b₀) → P b₀
  boundary p = subst P p p₀

  boundary-point : boundary refl ≡ p₀
  boundary-point = substRefl {B = P} p₀

  fiber-of-boundary : (y : P b₀)
    → fiber boundary y ≃ Path (Σ B P) (b₀ , p₀) (b₀ , y)
  fiber-of-boundary y = ΣPathTransport≃PathΣ (b₀ , p₀) (b₀ , y)

  boundary-isEquiv : isContr (Σ B P) → isEquiv boundary
  boundary-isEquiv total-contractible .equiv-proof y =
    isOfHLevelRespectEquiv 0 (invEquiv (fiber-of-boundary y))
      (isContr→isContrPath total-contractible (b₀ , p₀) (b₀ , y))

  loops-of-contractible-bundle : isContr (Σ B P)
    → ((b₀ ≡ b₀) , refl) ≃∙ (P b₀ , p₀)
  loops-of-contractible-bundle c =
    (boundary , boundary-isEquiv c) , boundary-point

  -- Keep the specified map visible in the public theorem.
  loops-of-contractible-bundle-map : (c : isContr (Σ B P))
    → fst (fst (loops-of-contractible-bundle c)) ≡ boundary
  loops-of-contractible-bundle-map c = refl
