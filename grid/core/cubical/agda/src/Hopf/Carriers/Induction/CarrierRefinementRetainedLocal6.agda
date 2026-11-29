{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementRetainedLocal6 where

-- Fixed lower full data are chosen over Kp. The only uniqueness of
-- normalized maps used here is licensed by the actual solidity of Kp.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (normalizedMapsContractible)
import Hopf.Carriers.Induction.CarrierRestrictionData6 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData6 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData7 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained6 as Previous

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
    using (Below; TotalProgram6; canonicalTotal6; insideImage; mapTotal6; totalProp6)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (Below; TotalProgram6; canonicalTotal6; insideImage)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv6; makePair6)
  module Target = Small.Target using (const9)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = Prior.Solid solidK
      using (ordinaryProgramFillers6; comparisonFillers6; interpretProgramFillers6; interpretFillers6)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localBefore6; localAfter6; localComparison6)

    localLarge6 : (p : C) → LP.TotalProgram6 (LP.Below p) (K p)
    localLarge6 p = LP.canonicalTotal6 (LP.Below p) (K p) (propK p) (LP.insideImage p)

    localLeft6 : (p : C) → SP.TotalProgram6 (SP.Below p) (K p)
    localLeft6 p = P.interpretProgramFillers6 (SP.Below p) (K p) (localLarge6 p)
      (P.ordinaryProgramFillers6 (SP.Below p) (K p) (localLarge6 p))

    localRight6 : (p : C) → SP.TotalProgram6 (SP.Below p) (K p)
    localRight6 p = SP.mapTotal6 (j p)
      (SP.canonicalTotal6 (SP.Below p) (T p) (propT p) (SP.insideImage p))

    abstract
      localProgram6 : (p : C) → localLeft6 p ≡ localRight6 p
      localProgram6 p = SP.totalProp6 (SP.Below p) (K p) (propK p) _ _

      localTailSquare6 : (p : C) →
        PathP (λ i → P.interpretFillers6 (SP.Below p) (K p) (localLarge6 p)
          (P.comparisonFillers6 (SP.Below p) (K p) (localLarge6 p) i)
          ≡ R.localAfter6 p)
          (R.localComparison6 p)
          (cong (Small.makePair6 (SP.Below p) (K p)) (localProgram6 p))
      localTailSquare6 p = isProp→PathP
        (λ i → isProp→isSet (isContr→isProp (normalizedMapsContractible
          (Target.const9 (K p) {X = X} , solidK p) (Small.constEnv6 (SP.Below p))))
          (P.interpretFillers6 (SP.Below p) (K p) (localLarge6 p)
            (P.comparisonFillers6 (SP.Below p) (K p) (localLarge6 p) i))
          (R.localAfter6 p))
        (R.localComparison6 p)
        (cong (Small.makePair6 (SP.Below p) (K p)) (localProgram6 p))
