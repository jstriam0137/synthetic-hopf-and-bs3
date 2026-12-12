{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementRetainedLocal5 where

-- Fixed lower full data are chosen over Kp. The only uniqueness of
-- normalized maps used here is licensed by the actual solidity of Kp.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (normalizedMapsContractible)
import Hopf.Carriers.Induction.CarrierRestrictionData5 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData5 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData6 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained5 as Previous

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
    using (Below; TotalProgram5; canonicalTotal5; insideImage; mapTotal5; totalProp5)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (Below; TotalProgram5; canonicalTotal5; insideImage)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv5; makePair5)
  module Target = Small.Target using (const9)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = Prior.Solid solidK
      using (ordinaryProgramFillers5; comparisonFillers5; interpretProgramFillers5; interpretFillers5)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localBefore5; localAfter5; localComparison5)

    localLarge5 : (p : C) → LP.TotalProgram5 (LP.Below p) (K p)
    localLarge5 p = LP.canonicalTotal5 (LP.Below p) (K p) (propK p) (LP.insideImage p)

    localLeft5 : (p : C) → SP.TotalProgram5 (SP.Below p) (K p)
    localLeft5 p = P.interpretProgramFillers5 (SP.Below p) (K p) (localLarge5 p)
      (P.ordinaryProgramFillers5 (SP.Below p) (K p) (localLarge5 p))

    localRight5 : (p : C) → SP.TotalProgram5 (SP.Below p) (K p)
    localRight5 p = SP.mapTotal5 (j p)
      (SP.canonicalTotal5 (SP.Below p) (T p) (propT p) (SP.insideImage p))

    abstract
      localProgram5 : (p : C) → localLeft5 p ≡ localRight5 p
      localProgram5 p = SP.totalProp5 (SP.Below p) (K p) (propK p) _ _

      localTailSquare5 : (p : C) →
        PathP (λ i → P.interpretFillers5 (SP.Below p) (K p) (localLarge5 p)
          (P.comparisonFillers5 (SP.Below p) (K p) (localLarge5 p) i)
          ≡ R.localAfter5 p)
          (R.localComparison5 p)
          (cong (Small.makePair5 (SP.Below p) (K p)) (localProgram5 p))
      localTailSquare5 p = isProp→PathP
        (λ i → isProp→isSet (isContr→isProp (normalizedMapsContractible
          (Target.const9 (K p) {X = X} , solidK p) (Small.constEnv5 (SP.Below p))))
          (P.interpretFillers5 (SP.Below p) (K p) (localLarge5 p)
            (P.comparisonFillers5 (SP.Below p) (K p) (localLarge5 p) i))
          (R.localAfter5 p))
        (R.localComparison5 p)
        (cong (Small.makePair5 (SP.Below p) (K p)) (localProgram5 p))
