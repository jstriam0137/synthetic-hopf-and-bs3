{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedLocalDomain where

-- A local section with its actual boundary environment and matching
-- path is a solid domain.  Its normalized unit stores the prescribed
-- environment constant literally, so cell normalization is a projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Cochains.LocalExtensionDataDomain using (LocalDomain; localDomainEquiv)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isContrΣ; isContrΠ)
open import Cubical.Data.Nat using (ℕ)
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Homotopy.CellOperatorNormalization as Normalization

module Construction {ℓX ℓS ℓE : Level}
  {X : Type ℓX} {S : Type ℓS} {E : Type ℓE}
  (sectionUnit : X ≃ S) (environmentConstant : X → E)
  (local : NormalizedMap (equivFun sectionUnit) environmentConstant) where

  Domain : Type (ℓ-max ℓS ℓE)
  Domain = LocalDomain (fst local)

  unit : X → Domain
  unit x = equivFun sectionUnit x , environmentConstant x , snd local x

  abstract
    unitEquiv : isEquiv unit
    unitEquiv = subst isEquiv (funExt bridge) (snd standard)
      where
      standard : X ≃ Domain
      standard = localDomainEquiv sectionUnit (fst local)

      bridge : (x : X) → equivFun standard x ≡ unit x
      bridge x i = equivFun sectionUnit x , snd local x (~ i) ,
        (λ j → snd local x (~ i ∨ j))

  equivalence : X ≃ Domain
  equivalence = unit , unitEquiv

  boundary : ∀ {ℓB} {B : Type ℓB} (constant : X → B) →
    NormalizedMap environmentConstant constant → NormalizedMap unit constant
  boundary constant reader =
    (λ z → fst reader (fst (snd z))) , snd reader

-- A stage extends a contractible predecessor by complete operators on its
-- local domains. The presentation of each local environment is explicit data;
-- in particular, later stages may supply a different presentation bridge.
record LocalStepData {ℓ : Level} (C X : Type ℓ) : Type (ℓ-suc ℓ) where
  field
    Previous : Type ℓ
    previousContractible : isContr Previous
    Section Environment Boundary : C → Type ℓ
    sectionUnit : (p : C) → X ≃ Section p
    environmentConstant : (p : C) → X → Environment p
    boundaryConstant : (p : C) → X → Boundary p
    localPair : (p : C) →
      NormalizedMap (equivFun (sectionUnit p)) (environmentConstant p)
    reader : Previous → (p : C) →
      NormalizedMap (environmentConstant p) (boundaryConstant p)

module Extension {ℓ : Level} {C X : Type ℓ}
  (rank : C → ℕ) (n : ℕ) (setup : LocalStepData C X) where
  open LocalStepData setup

  module LocalDomain (p : C) = Construction (sectionUnit p)
    (environmentConstant p) (localPair p)

  localBoundary : (m : Previous) (p : C) →
    NormalizedMap (LocalDomain.unit p) (boundaryConstant p)
  localBoundary m p = LocalDomain.boundary p (boundaryConstant p) (reader m p)

  Choices : Previous → C → Type ℓ
  Choices m p = Op.Operators (LocalDomain.unit p) (boundaryConstant p) (localBoundary m p)

  Model : Type ℓ
  Model = Σ Previous (λ m → (p : C) → rank p ≡ n → Choices m p)

  model : (m : Previous) → ((p : C) → rank p ≡ n → Choices m p) → Model
  model m choice = m , choice

  previous : Model → Previous
  previous = fst

  choose : (m : Model) → (p : C) → rank p ≡ n → Choices (previous m) p
  choose = snd

  modelView : Iso Model (Σ Previous (λ m → (p : C) → rank p ≡ n → Choices m p))
  modelView .Iso.fun m = previous m , choose m
  modelView .Iso.inv m = model (fst m) (snd m)
  modelView .Iso.sec m = refl
  modelView .Iso.ret m = refl

  abstract
    unique : isContr Model
    unique = isContrΣ previousContractible λ m → isContrΠ λ p → isContrΠ λ r →
      Op.Solid.operatorsContractible (LocalDomain.equivalence p)
        (boundaryConstant p) (localBoundary m p)

  localField : (m : Model) (p : C) (r : rank p ≡ n)
    (boundary : Environment p) (s : Section p)
    (path : boundary ≡ fst (localPair p) s) →
    Σ X (λ y → fst (reader (previous m) p) boundary ≡ boundaryConstant p y)
  localField m p r boundary s path = fst (choose m p r) (s , boundary , path)

  localPoint : (m : Model) (p : C) (r : rank p ≡ n)
    (boundary : Environment p) (s : Section p)
    (path : boundary ≡ fst (localPair p) s) →
    fst (localField m p r boundary s path) ≡ fst (fst (choose m p r) (s , boundary , path))
  localPoint m p r boundary s path = refl

  module CellNormalization (m : Model) (p : C) (r : rank p ≡ n) =
    Normalization.Construction (LocalDomain.unit p) (boundaryConstant p)
      (localBoundary (previous m) p) (choose m p r)

  keepCell : (m : Model) (p : C) (r : rank p ≡ n) (x : X) → CellNormalization.Normal m p r x
  keepCell m p r x = CellNormalization.normal m p r x
