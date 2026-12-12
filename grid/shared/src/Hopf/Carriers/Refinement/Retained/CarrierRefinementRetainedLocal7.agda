{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedLocal7 where

-- Fixed lower full data are chosen over Kp. The only uniqueness of
-- normalized maps used here is licensed by the actual solidity of Kp.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (normalizedMapsContractible)
import Hopf.Carriers.Induction.CarrierRestrictionData7 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData7 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData8 as Refinement
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetained7 as Previous

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T K : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (propK : (p : C) (d : D) → isProp (K p d))
  (insideT : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (insideK : (q p : C) → pr q p → (d : D) → K q d → K p d)
  (j : (p : C) (d : D) → T p d → K p d)
  (X : Type ℓ) where

  module SP = Programs.Construction C D pr le weak rank ident T propT insideT
    using (Below; TotalProgram7; canonicalTotal7; insideImage; mapTotal7; totalProp7)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (Below; TotalProgram7; canonicalTotal7; insideImage)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv7; makePair7)
  module Target = Small.Target using (const9)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = Prior.Solid solidK
      using (ordinaryProgramFillers7; comparisonFillers7; interpretProgramFillers7; interpretFillers7)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localBefore7; localAfter7; localComparison7)

    localLarge7 : (p : C) → LP.TotalProgram7 (LP.Below p) (K p)
    localLarge7 p = LP.canonicalTotal7 (LP.Below p) (K p) (propK p) (LP.insideImage p)

    localLeft7 : (p : C) → SP.TotalProgram7 (SP.Below p) (K p)
    localLeft7 p = P.interpretProgramFillers7 (SP.Below p) (K p) (localLarge7 p)
      (P.ordinaryProgramFillers7 (SP.Below p) (K p) (localLarge7 p))

    localRight7 : (p : C) → SP.TotalProgram7 (SP.Below p) (K p)
    localRight7 p = SP.mapTotal7 (j p)
      (SP.canonicalTotal7 (SP.Below p) (T p) (propT p) (SP.insideImage p))

    abstract
      localProgram7 : (p : C) → localLeft7 p ≡ localRight7 p
      localProgram7 p = SP.totalProp7 (SP.Below p) (K p) (propK p) _ _

      localTailSquare7 : (p : C) →
        PathP (λ i → P.interpretFillers7 (SP.Below p) (K p) (localLarge7 p)
          (P.comparisonFillers7 (SP.Below p) (K p) (localLarge7 p) i)
          ≡ R.localAfter7 p)
          (R.localComparison7 p)
          (cong (Small.makePair7 (SP.Below p) (K p)) (localProgram7 p))
      localTailSquare7 p = isProp→PathP
        (λ i → isProp→isSet (isContr→isProp (normalizedMapsContractible
          (Target.const9 (K p) {X = X} , solidK p) (Small.constEnv7 (SP.Below p))))
          (P.interpretFillers7 (SP.Below p) (K p) (localLarge7 p)
            (P.comparisonFillers7 (SP.Below p) (K p) (localLarge7 p) i))
          (R.localAfter7 p))
        (R.localComparison7 p)
        (cong (Small.makePair7 (SP.Below p) (K p)) (localProgram7 p))
