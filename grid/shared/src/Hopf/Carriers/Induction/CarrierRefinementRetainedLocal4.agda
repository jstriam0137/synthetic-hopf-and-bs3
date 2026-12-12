{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementRetainedLocal4 where

-- Fixed lower full data are chosen over Kp. The only uniqueness of
-- normalized maps used here is licensed by the actual solidity of Kp.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (normalizedMapsContractible)
import Hopf.Carriers.Induction.CarrierRestrictionData4 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData4 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData5 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained4 as Previous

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
    using (Below; TotalProgram4; canonicalTotal4; insideImage; mapTotal4; totalProp4)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (Below; TotalProgram4; canonicalTotal4; insideImage)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv4; makePair4)
  module Target = Small.Target using (const9)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = Prior.Solid solidK
      using (ordinaryProgramFillers4; comparisonFillers4; interpretProgramFillers4; interpretFillers4)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localBefore4; localAfter4; localComparison4)

    localLarge4 : (p : C) → LP.TotalProgram4 (LP.Below p) (K p)
    localLarge4 p = LP.canonicalTotal4 (LP.Below p) (K p) (propK p) (LP.insideImage p)

    localLeft4 : (p : C) → SP.TotalProgram4 (SP.Below p) (K p)
    localLeft4 p = P.interpretProgramFillers4 (SP.Below p) (K p) (localLarge4 p)
      (P.ordinaryProgramFillers4 (SP.Below p) (K p) (localLarge4 p))

    localRight4 : (p : C) → SP.TotalProgram4 (SP.Below p) (K p)
    localRight4 p = SP.mapTotal4 (j p)
      (SP.canonicalTotal4 (SP.Below p) (T p) (propT p) (SP.insideImage p))

    abstract
      localProgram4 : (p : C) → localLeft4 p ≡ localRight4 p
      localProgram4 p = SP.totalProp4 (SP.Below p) (K p) (propK p) _ _

      localTailSquare4 : (p : C) →
        PathP (λ i → P.interpretFillers4 (SP.Below p) (K p) (localLarge4 p)
          (P.comparisonFillers4 (SP.Below p) (K p) (localLarge4 p) i)
          ≡ R.localAfter4 p)
          (R.localComparison4 p)
          (cong (Small.makePair4 (SP.Below p) (K p)) (localProgram4 p))
      localTailSquare4 p = isProp→PathP
        (λ i → isProp→isSet (isContr→isProp (normalizedMapsContractible
          (Target.const9 (K p) {X = X} , solidK p) (Small.constEnv4 (SP.Below p))))
          (P.interpretFillers4 (SP.Below p) (K p) (localLarge4 p)
            (P.comparisonFillers4 (SP.Below p) (K p) (localLarge4 p) i))
          (R.localAfter4 p))
        (R.localComparison4 p)
        (cong (Small.makePair4 (SP.Below p) (K p)) (localProgram4 p))
