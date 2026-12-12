{-# OPTIONS --safe --cubical #-}

-- A normalized extension operator for a contractible carrier.
-- Contractibility concerns the operator on every input section, together
-- with its prescribed action on constants.  It is not contractibility of
-- an arbitrary fixed-boundary filler space in the target.
module Hopf.Carriers.Base.CarrierExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma

open import Hopf.Cochains.CochainMatching

private
  variable
    ℓX ℓT ℓB ℓR ℓZ : Level

-- Restriction of dependent sections along an equivalence is itself an
-- equivalence.  Its forward map is literal precomposition, so the later
-- normalization predicate has exactly the desired computational boundary.
dependentPrecomposeIso : {X : Type ℓX} {T : Type ℓT}
  (unit : X ≃ T) (Z : T → Type ℓZ)
  → Iso ((t : T) → Z t) ((x : X) → Z (equivFun unit x))
dependentPrecomposeIso {X = X} {T = T} unit Z = result
  where
  evaluate : ((x : X) → Z (equivFun unit x))
    → (t : T) → fiber (equivFun unit) t → Z t
  evaluate f t (x , p) = transport (λ i → Z (p i)) (f x)

  extendSection : ((x : X) → Z (equivFun unit x)) → (t : T) → Z t
  extendSection f t = evaluate f t (equivCtr unit t)

  result : Iso ((t : T) → Z t) ((x : X) → Z (equivFun unit x))
  result .Iso.fun f x = f (equivFun unit x)
  result .Iso.inv = extendSection
  result .Iso.sec f = funExt λ x →
    cong (evaluate f (equivFun unit x))
      (equivCtrPath unit (equivFun unit x) (x , refl))
    ∙ transportRefl (f x)
  result .Iso.ret f = funExt λ t →
    fromPathP (λ i → f (secEq unit t i))

module Extension {X : Type ℓX} {T : Type ℓT} {B : Type ℓB}
  (unit : X ≃ T) (boundary : T → B) (constant : X → B)
  (R : B → B → Type ℓR)
  (functional : Functional R)
  (onConstants : (x : X) → R (constant x) (boundary (equivFun unit x)))
  (diagonal : (x y : X) → x ≡ y → R (constant x) (constant y))
  where

  CarrierCell : T → Type (ℓ-max ℓX ℓB)
  CarrierCell t = Σ X (λ y → boundary t ≡ constant y)

  ConstantCoherence : (x : X) → CarrierCell (equivFun unit x)
    → Type (ℓ-max ℓX ℓR)
  ConstantCoherence x z =
    Σ (x ≡ fst z)
      (λ p → PathP (λ i → R (constant x) (snd z i))
        (onConstants x) (diagonal x (fst z) p))

  NormalizedCell : Type (ℓ-max ℓT (ℓ-max ℓX (ℓ-max ℓB ℓR)))
  NormalizedCell =
    Σ ((t : T) → CarrierCell t)
      (λ f → (x : X) → ConstantCoherence x (f (equivFun unit x)))

  private
    PointwiseNormalization : Type (ℓ-max ℓX (ℓ-max ℓB ℓR))
    PointwiseNormalization =
      (x : X) → Σ (CarrierCell (equivFun unit x)) (ConstantCoherence x)

    pointwiseContractible : isContr PointwiseNormalization
    pointwiseContractible = isContrΠ λ x →
      cellFunctional (λ (a b : X) → a ≡ b) R refl (onConstants x)
        constant (diagonal x) (isContrSingl x) (functional (constant x))

    restrictionEquiv :
      ((t : T) → CarrierCell t)
      ≃ ((x : X) → CarrierCell (equivFun unit x))
    restrictionEquiv = isoToEquiv (dependentPrecomposeIso unit CarrierCell)

    normalizedEquiv : NormalizedCell ≃ PointwiseNormalization
    normalizedEquiv =
      compEquiv
        (Σ-cong-equiv-fst {B = λ f → (x : X) → ConstantCoherence x (f x)}
          restrictionEquiv)
        (invEquiv Σ-Π-≃)

  uniqueCarrierCell : isContr NormalizedCell
  uniqueCarrierCell =
    isOfHLevelRespectEquiv 0 (invEquiv normalizedEquiv) pointwiseContractible

  -- The selected operator and its full constant-input normalization law.
  carrierCell : (t : T) → CarrierCell t
  carrierCell = fst (fst uniqueCarrierCell)

  carrierCellConstant : (x : X)
    → ConstantCoherence x (carrierCell (equivFun unit x))
  carrierCellConstant = snd (fst uniqueCarrierCell)

  -- Comparing two normalized operators retains their normalization data.
  normalizedCellPath : (f g : NormalizedCell) → f ≡ g
  normalizedCellPath = isContr→isProp uniqueCarrierCell
