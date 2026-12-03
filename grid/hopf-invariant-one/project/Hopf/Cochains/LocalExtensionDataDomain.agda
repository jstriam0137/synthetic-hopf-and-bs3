{-# OPTIONS --safe --cubical #-}
module Hopf.Cochains.LocalExtensionDataDomain where

-- A section together with an arbitrary boundary environment and its
-- specified path to the local environment is equivalent to the section.
-- This makes complete local-field comparison solid without treating the
-- arbitrary ambient environment or its path fields as propositions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using
  (Package; constantCell; packageNormalizedIso)

private
  variable
    ℓX ℓS ℓE ℓB ℓR : Level

LocalDomain : {S : Type ℓS} {E : Type ℓE} → (S → E) → Type (ℓ-max ℓS ℓE)
LocalDomain {S = S} {E = E} local = Σ S (λ s → Σ E (λ e → e ≡ local s))

localDomainIso : {S : Type ℓS} {E : Type ℓE}
  (local : S → E) → Iso S (LocalDomain local)
localDomainIso local .Iso.fun s = s , local s , refl
localDomainIso local .Iso.inv = fst
localDomainIso local .Iso.sec (s , e , p) i = s , p (~ i) , (λ j → p (~ i ∨ j))
localDomainIso local .Iso.ret s = refl

localDomainEquiv : {X : Type ℓX} {S : Type ℓS} {E : Type ℓE}
  (unit : X ≃ S) (local : S → E) → X ≃ LocalDomain local
localDomainEquiv unit local = compEquiv unit (isoToEquiv (localDomainIso local))

composePackage : {X : Type ℓX} {R : Type ℓR} {S : Type ℓS} {B : Type ℓB}
  (unit : X → R) (middle : X → S) (constant : X → B) →
  NormalizedMap unit middle → Package middle constant → Package unit constant
composePackage unit middle constant first second =
  Iso.inv (packageNormalizedIso unit constant)
    (composeNormalized unit middle (constantCell constant) first
      (Iso.fun (packageNormalizedIso middle constant) second))

composePackageBoundary :
  {X : Type ℓX} {R : Type ℓR} {S : Type ℓS} {B : Type ℓB}
  (unit : X → R) (middle : X → S) (constant : X → B)
  (first : NormalizedMap unit middle) (second : Package middle constant) →
  fst (composePackage unit middle constant first second)
    ≡ composeNormalized unit middle constant first (fst second)
composePackageBoundary unit middle constant first second i =
  fst (fst (composePackage unit middle constant first second)) ,
  (λ x → cong-∙ fst
    (snd (Iso.fun (packageNormalizedIso middle constant) second) x)
    (cong (fst (Iso.fun (packageNormalizedIso middle constant) second)) (snd first x)) i)

module Change
  {X : Type ℓX} {S : Type ℓS} {T : Type ℓR}
  {E : Type ℓE} {F : Type ℓB}
  (unit : X → S) (restriction : S → T)
  (localS : S → E) (localT : T → F)
  (environment : NormalizedMap (λ x → localS (unit x))
    (λ x → localT (restriction (unit x)))) where

  localBefore : NormalizedMap unit (λ x → localT (restriction (unit x)))
  localBefore = (λ s → fst environment (localS s)) , snd environment

  localAfter : NormalizedMap unit (λ x → localT (restriction (unit x)))
  localAfter = (λ s → localT (restriction s)) , (λ x → refl)

  module Compatible (comparison : localBefore ≡ localAfter) where
    open import Hopf.Foundations.NormalizedComparisonSquare using (normalizedComparisonLeftUnit)

    domainMap : LocalDomain localS → LocalDomain localT
    domainMap (s , e , p) = restriction s , fst environment e ,
      cong (fst environment) p ∙ cong (λ pair → fst pair s) comparison

    domainPair : NormalizedMap
      (λ x → unit x , localS (unit x) , refl)
      (λ x → restriction (unit x) , localT (restriction (unit x)) , refl)
    domainPair = domainMap , λ x i → restriction (unit x) , snd environment x i ,
      normalizedComparisonLeftUnit comparison x i

module Compare
  {X : Type ℓX} {S : Type ℓS} {E : Type ℓE} {B : Type ℓB}
  (unit : X ≃ S) (local : S → E) (constant : X → B) where
  import Hopf.Foundations.NormalizedCellOperators as Op

  packageOverBoundary :
    (left right : Package (equivFun (localDomainEquiv unit local)) constant)
    (boundary : fst left ≡ fst right) → left ≡ right
  packageOverBoundary left right boundary i = boundary i ,
    Op.operatorPath (localDomainEquiv unit local) constant boundary (snd left) (snd right) i

  prescribedBoundary :
    (left right : Package (equivFun (localDomainEquiv unit local)) constant)
    (boundary : fst left ≡ fst right) →
    cong fst (packageOverBoundary left right boundary) ≡ boundary
  prescribedBoundary left right boundary = refl
