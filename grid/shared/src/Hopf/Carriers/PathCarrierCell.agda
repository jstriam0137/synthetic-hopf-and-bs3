{-# OPTIONS --safe --cubical #-}

-- The cell normalization square can be used directly as a Cubical record
-- path. No recursively generated relation witness or identity decoder is
-- needed for this part of the carrier construction.
module Hopf.Carriers.PathCarrierCell where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
import Hopf.Carriers.Base.CarrierExtension as General

private
  variable
    ℓX ℓT ℓB : Level

-- Rotating this square is an exact isomorphism. The boundary, point path,
-- and all higher matching information remain present on both sides.
cellNormalizationIso : {X : Type ℓX} {B : Type ℓB}
  (constant : X → B) {x y : X} {b : B}
  (keep : constant x ≡ b) (edge : b ≡ constant y)
  → Iso
      (Σ (x ≡ y) (λ q →
        PathP (λ i → constant x ≡ edge i) keep (cong constant q)))
      (PathP (λ i → Σ X (λ z → keep i ≡ constant z))
        (x , refl) (y , edge))
cellNormalizationIso constant keep edge .Iso.fun (q , square) i =
  q i , λ j → square j i
cellNormalizationIso constant keep edge .Iso.inv path =
  (λ i → fst (path i)) , (λ j i → snd (path i) j)
cellNormalizationIso constant keep edge .Iso.sec path = refl
cellNormalizationIso constant keep edge .Iso.ret pair = refl

module Extension {X : Type ℓX} {T : Type ℓT} {B : Type ℓB}
  (unit : X ≃ T) (boundary : T → B) (constant : X → B)
  (onConstants : (x : X) → constant x ≡ boundary (equivFun unit x))
  where

  module E = General.Extension unit boundary constant (Path B)
    isContrSingl onConstants (λ x y p → cong constant p)

  open E public using
    ( CarrierCell; ConstantCoherence; NormalizedCell
    ; uniqueCarrierCell; carrierCell; carrierCellConstant )

  -- This is precisely the field path needed when a cochain's lower
  -- component follows onConstants. Its endpoints compute literally.
  constantCellPath : (x : X) →
    PathP (λ i → Σ X (λ y → onConstants x i ≡ constant y))
      (x , refl) (carrierCell (equivFun unit x))
  constantCellPath x = Iso.fun
    (cellNormalizationIso constant (onConstants x)
      (snd (carrierCell (equivFun unit x))))
    (carrierCellConstant x)

  compareNormalized : (f g : NormalizedCell) → f ≡ g
  compareNormalized = isContr→isProp uniqueCarrierCell
