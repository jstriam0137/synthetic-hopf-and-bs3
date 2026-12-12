{-# OPTIONS --safe --cubical #-}

-- A cell operator over a complete boundary map and its constant-input
-- path. Transporting this package preserves the whole normalization,
-- including the square required by the next cochain layer.
module Hopf.Foundations.NormalizedCellOperators where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
import Hopf.Carriers.PathCarrierCell as Cells

private
  variable
    ℓX ℓT ℓB : Level

Operators : {X : Type ℓX} {T : Type ℓT} {B : Type ℓB}
  (unit : X → T) (constant : X → B)
  → NormalizedMap unit constant → Type (ℓ-max ℓX (ℓ-max ℓT ℓB))
Operators {X = X} {T = T} unit constant (boundary , keep) =
  Σ ((t : T) → Σ X (λ y → boundary t ≡ constant y))
    (λ f → (x : X) →
      PathP (λ i → Σ X (λ y → keep x i ≡ constant y))
        (x , refl) (f (unit x)))

module Solid {X : Type ℓX} {T : Type ℓT} {B : Type ℓB}
  (unit : X ≃ T) (constant : X → B)
  (boundaryData : NormalizedMap (equivFun unit) constant) where

  module E = Cells.Extension unit (fst boundaryData) constant (snd boundaryData)

  normalizedOperatorEquiv : E.NormalizedCell ≃ Operators (equivFun unit) constant boundaryData
  normalizedOperatorEquiv = Σ-cong-equiv-snd λ f →
    equivΠCod λ x → isoToEquiv
      (Cells.cellNormalizationIso constant (snd boundaryData x) (snd (f (equivFun unit x))))

  operatorsContractible : isContr (Operators (equivFun unit) constant boundaryData)
  operatorsContractible =
    isOfHLevelRespectEquiv 0 normalizedOperatorEquiv E.uniqueCarrierCell

-- No solidity hypothesis is required to transport already constructed
-- operators. In particular the ambient region itself may be a sphere.
changeBoundary : {X : Type ℓX} {T : Type ℓT} {B : Type ℓB}
  (unit : X → T) (constant : X → B)
  {a b : NormalizedMap unit constant} → a ≡ b
  → Operators unit constant b → Operators unit constant a
changeBoundary unit constant p = subst (Operators unit constant) (sym p)

changeBoundaryRefl : {X : Type ℓX} {T : Type ℓT} {B : Type ℓB}
  (unit : X → T) (constant : X → B)
  {a : NormalizedMap unit constant} (op : Operators unit constant a) →
  changeBoundary unit constant refl op ≡ op
changeBoundaryRefl unit constant op = transportRefl op

-- Coherent comparison for a varying normalized boundary on a solid
-- input. Its proof uses contractibility of complete operators, never an
-- arbitrary fixed-boundary filler type.
operatorPath : {X : Type ℓX} {T : Type ℓT} {B : Type ℓB}
  (unit : X ≃ T) (constant : X → B)
  {a b : NormalizedMap (equivFun unit) constant} (p : a ≡ b)
  (f : Operators (equivFun unit) constant a)
  (g : Operators (equivFun unit) constant b)
  → PathP (λ i → Operators (equivFun unit) constant (p i)) f g
operatorPath unit constant p = isProp→PathP λ i →
  isContr→isProp (Solid.operatorsContractible unit constant (p i))
