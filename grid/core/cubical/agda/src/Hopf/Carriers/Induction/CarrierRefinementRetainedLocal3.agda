{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementRetainedLocal3 where

-- Fixed lower full data are chosen over Kp. The only uniqueness of
-- normalized maps used here is licensed by the actual solidity of Kp.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (normalizedMapsContractible)
import Hopf.Carriers.Induction.CarrierRestrictionData3 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData3 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData4 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained3 as Previous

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
    using (Below; TotalProgram3; canonicalTotal3; insideImage; mapTotal3; totalProp3)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (Below; TotalProgram3; canonicalTotal3; insideImage)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv3; makePair3)
  module Target = Small.Target using (const9)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = Prior.Solid solidK
      using (ordinaryProgramFillers3; comparisonFillers3; interpretProgramFillers3; interpretFillers3)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localBefore3; localAfter3; localComparison3)

    localLarge3 : (p : C) → LP.TotalProgram3 (LP.Below p) (K p)
    localLarge3 p = LP.canonicalTotal3 (LP.Below p) (K p) (propK p) (LP.insideImage p)

    localLeft3 : (p : C) → SP.TotalProgram3 (SP.Below p) (K p)
    localLeft3 p = P.interpretProgramFillers3 (SP.Below p) (K p) (localLarge3 p)
      (P.ordinaryProgramFillers3 (SP.Below p) (K p) (localLarge3 p))

    localRight3 : (p : C) → SP.TotalProgram3 (SP.Below p) (K p)
    localRight3 p = SP.mapTotal3 (j p)
      (SP.canonicalTotal3 (SP.Below p) (T p) (propT p) (SP.insideImage p))

    abstract
      localProgram3 : (p : C) → localLeft3 p ≡ localRight3 p
      localProgram3 p = SP.totalProp3 (SP.Below p) (K p) (propK p) _ _

      localTailSquare3 : (p : C) →
        PathP (λ i → P.interpretFillers3 (SP.Below p) (K p) (localLarge3 p)
          (P.comparisonFillers3 (SP.Below p) (K p) (localLarge3 p) i)
          ≡ R.localAfter3 p)
          (R.localComparison3 p)
          (cong (Small.makePair3 (SP.Below p) (K p)) (localProgram3 p))
      localTailSquare3 p = isProp→PathP
        (λ i → isProp→isSet (isContr→isProp (normalizedMapsContractible
          (Target.const9 (K p) {X = X} , solidK p) (Small.constEnv3 (SP.Below p))))
          (P.interpretFillers3 (SP.Below p) (K p) (localLarge3 p)
            (P.comparisonFillers3 (SP.Below p) (K p) (localLarge3 p) i))
          (R.localAfter3 p))
        (R.localComparison3 p)
        (cong (Small.makePair3 (SP.Below p) (K p)) (localProgram3 p))
