{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedOperatorPrecomposition where

-- Precompose the complete local operator when the constants are literal.
-- Both the cell and its constant normalization remain in the package.
open import Cubical.Foundations.Prelude
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedCellOperators using (Operators)

private
  variable
    ℓX ℓR ℓS ℓB : Level

strictPrecomposeOperator :
  {X : Type ℓX} {R : Type ℓR} {S : Type ℓS} {B : Type ℓB}
  (unit : X → R) (restriction : R → S) (constant : X → B)
  (boundary : NormalizedMap (λ x → restriction (unit x)) constant) →
  Operators (λ x → restriction (unit x)) constant boundary →
  Operators unit constant (strictPrecomposeNormalized unit restriction constant boundary)
strictPrecomposeOperator unit restriction constant boundary op =
  (λ s → fst op (restriction s)) , snd op
