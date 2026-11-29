{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.FamilyRestriction where

-- Base change preserves the actual fibres of a map between bases.
-- The equivalence below retains the displayed map of total spaces.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma

module Restriction {ℓd ℓb ℓq : Level} {D : Type ℓd} {B : Type ℓb}
  (Q : B → Type ℓq) (u : D → B) where

  restriction : Σ D (Q ∘ u) → Σ B Q
  restriction (d , x) = u d , x

  module Fibre (b : B) (y : Q b) where
    private
      nested : Type (ℓ-max ℓd (ℓ-max ℓb ℓq))
      nested = Σ[ d ∈ D ] Σ[ p ∈ u d ≡ b ] fiber (subst Q p) y

      rearrange : Iso
        (Σ[ t ∈ Σ D (Q ∘ u) ] ΣPathTransport (restriction t) (b , y)) nested
      rearrange .Iso.fun ((d , x) , p , q) = d , p , x , q
      rearrange .Iso.inv (d , p , x , q) = (d , x) , p , q
      rearrange .Iso.sec _ = refl
      rearrange .Iso.ret _ = refl

    restriction-fiber : fiber restriction (b , y) ≃ fiber u b
    restriction-fiber = compEquiv
      (Σ-cong-equiv-snd (λ t → invEquiv (ΣPathTransport≃PathΣ (restriction t) (b , y))))
      (compEquiv (isoToEquiv rearrange)
        (Σ-cong-equiv-snd (λ d → Σ-contractSnd (λ p → substEquiv Q p .snd .equiv-proof y))))

  restriction-truncated : (n : ℕ) → isOfHLevelFun n u → isOfHLevelFun n restriction
  restriction-truncated n bound (b , y) = isOfHLevelRespectEquiv n
    (invEquiv (Fibre.restriction-fiber b y)) (bound b)
