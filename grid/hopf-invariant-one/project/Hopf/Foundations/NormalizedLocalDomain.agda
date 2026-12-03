{-# OPTIONS --safe --cubical #-}
module Hopf.Foundations.NormalizedLocalDomain where

-- A local section with its actual boundary environment and matching
-- path is a solid domain.  Its normalized unit stores the prescribed
-- environment constant literally, so cell normalization is a projection.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Cochains.LocalExtensionDataDomain using (LocalDomain; localDomainEquiv)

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
