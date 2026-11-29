{-# OPTIONS --safe --cubical #-}

-- Constant-normalized maps out of a solid carrier form a contractible
-- type. The entire normalization path is retained in this statement.
module Hopf.Foundations.NormalizedMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism

private
  variable
    ℓX ℓS ℓT ℓB : Level

NormalizedMap : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  → (X → S) → (X → B) → Type (ℓ-max ℓX (ℓ-max ℓS ℓB))
NormalizedMap {X = X} {S = S} {B = B} unit constant =
  Σ (S → B) (λ f → (x : X) → constant x ≡ f (unit x))

normalizationFiberIso : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X → S) (constant : X → B)
  → Iso (NormalizedMap unit constant)
      (fiber (λ (f : S → B) → f ∘ unit) constant)
normalizationFiberIso unit constant .Iso.fun (f , keep) =
  f , λ i x → keep x (~ i)
normalizationFiberIso unit constant .Iso.inv (f , p) =
  f , λ x i → p (~ i) x
normalizationFiberIso unit constant .Iso.sec _ = refl
normalizationFiberIso unit constant .Iso.ret _ = refl

normalizedMapsContractible : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X ≃ S) (constant : X → B)
  → isContr (NormalizedMap (equivFun unit) constant)
normalizedMapsContractible unit constant =
  isOfHLevelRetractFromIso 0
    (normalizationFiberIso (equivFun unit) constant)
    (isEquivPreComp unit .equiv-proof constant)

-- A restriction between solid carriers is an equivalence whenever it
-- preserves the displayed constants. No equality of chosen inverses is
-- assumed, and the preservation law may be a genuine path.
solidRestrictionEquiv : {X : Type ℓX} {S : Type ℓS} {T : Type ℓT}
  (source : X ≃ S) (target : X ≃ T) (restriction : S → T)
  → ((x : X) → restriction (equivFun source x) ≡ equivFun target x)
  → isEquiv restriction
solidRestrictionEquiv source target restriction keep =
  isEquiv[f∘equivFunA≃B]→isEquiv[f] restriction source
    (subst isEquiv (sym (funExt keep)) (snd target))

precomposeNormalized : {X : Type ℓX} {S : Type ℓS}
  {T : Type ℓT} {B : Type ℓB}
  (us : X → S) (ut : X → T) (constant : X → B)
  (restriction : S → T)
  → ((x : X) → restriction (us x) ≡ ut x)
  → NormalizedMap ut constant → NormalizedMap us constant
precomposeNormalized us ut constant restriction keep (f , normal) =
  (f ∘ restriction) , λ x → normal x ∙ sym (cong f (keep x))

-- Comparing whole normalized operators also compares their constant
-- computations. This is the source of higher coherence for solid inputs.
compareNormalized : {X : Type ℓX} {S : Type ℓS} {B : Type ℓB}
  (unit : X ≃ S) (constant : X → B)
  → (f g : NormalizedMap (equivFun unit) constant) → f ≡ g
compareNormalized unit constant =
  isContr→isProp (normalizedMapsContractible unit constant)
