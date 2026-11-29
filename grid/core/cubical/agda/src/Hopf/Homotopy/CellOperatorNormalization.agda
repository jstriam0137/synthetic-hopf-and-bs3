{-# OPTIONS --safe --cubical #-}
module Hopf.Homotopy.CellOperatorNormalization where

-- A named view of the normalization already stored by a complete cell
-- operator.  Keeping this interface neutral avoids reconstructing large
-- endpoint types every time the certificate is projected.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedCellOperators using (Operators)

module Construction {ℓX ℓS ℓB : Level}
  {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B) (boundary : NormalizedMap unit constant)
  (operator : Operators unit constant boundary) where

  Normal : X → Type (ℓ-max ℓX ℓB)
  Normal x = PathP
    (λ i → Σ X (λ y → snd boundary x i ≡ constant y))
    (x , refl) (fst operator (unit x))

  normal : (x : X) → Normal x
  normal = snd operator
