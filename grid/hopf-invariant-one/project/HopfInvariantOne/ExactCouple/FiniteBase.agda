{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.ExactCouple.FiniteBase where

-- The finite diagram chase underlying manuscript Lemma "Finite base-case
-- obstruction".  The groups are the indicated degrees of a relative LES.
-- Exactness gives mere preimages; no choice of representatives is made.
--
-- This module proves the cycle-and-lift statement.  A construction of E2 and
-- its secondary differential must still turn this representative into an
-- equality in the E2 quotient.  No such construction is assumed here.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT

private
  variable
    ℓ : Level

zero-of : (G : AbGroup ℓ) → G .fst
zero-of G = AbGroupStr.0g (G .snd)

record FiniteBaseData (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    -- D_s = pi_k(T_s); E_s = pi_(k+1)(T_s,T_(s+1)) for s = 0,1.
    -- Q2 is pi_k(T_2,T_3), the target of d1 from E1.
    D0 D1 D2 D3 E0 E1 Q2 : AbGroup ℓ

    i₀ : AbGroupHom D1 D0
    i₁ : AbGroupHom D2 D1
    i₂ : AbGroupHom D3 D2
    boundary0 : AbGroupHom E0 D1
    boundary1 : AbGroupHom E1 D2
    q2 : AbGroupHom D2 Q2

    exact-at-D1 : (y : D1 .fst)
      → i₀ .fst y ≡ zero-of D0
      → PT.∥ Σ[ x ∈ E0 .fst ] (boundary0 .fst x ≡ y) ∥₁

    exact-at-D2 : (y : D2 .fst)
      → i₁ .fst y ≡ zero-of D1
      → PT.∥ Σ[ x ∈ E1 .fst ] (boundary1 .fst x ≡ y) ∥₁

    q2-after-i₂ : (a : D3 .fst)
      → q2 .fst (i₂ .fst a) ≡ zero-of Q2

    E0-vanishes : (x : E0 .fst) → x ≡ zero-of E0

module _ (diagram : FiniteBaseData ℓ) where
  open FiniteBaseData diagram

  d1 : E1 .fst → Q2 .fst
  d1 x = q2 .fst (boundary1 .fst x)

  -- The zeroth-layer vanishing first kills the image in filtration one.
  image-in-D1-vanishes : (a : D3 .fst)
    → i₀ .fst (i₁ .fst (i₂ .fst a)) ≡ zero-of D0
    → i₁ .fst (i₂ .fst a) ≡ zero-of D1
  image-in-D1-vanishes a killed =
    PT.rec (AbGroupStr.is-set (D1 .snd) _ _)
      (λ { (x , boundary-x) →
        sym boundary-x
        ∙ cong (boundary0 .fst) (E0-vanishes x)
        ∙ IsGroupHom.pres1 (boundary0 .snd) })
      (exact-at-D1 (i₁ .fst (i₂ .fst a)) killed)

  -- The supplied element a itself is the second lift of the cycle x.
  BaseWitness : D3 .fst → Type ℓ
  BaseWitness a = Σ[ x ∈ E1 .fst ]
    ((boundary1 .fst x ≡ i₂ .fst a) × (d1 x ≡ zero-of Q2))

  finite-base : (a : D3 .fst)
    → i₀ .fst (i₁ .fst (i₂ .fst a)) ≡ zero-of D0
    → PT.∥ BaseWitness a ∥₁
  finite-base a killed = PT.map
    (λ { (x , boundary-x) →
      x , boundary-x , cong (q2 .fst) boundary-x ∙ q2-after-i₂ a })
    (exact-at-D2 (i₂ .fst a) (image-in-D1-vanishes a killed))
