{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementCanonicalCell3Filler where

-- The whole normalized local comparison is represented by structural
-- interpretation followed by a path of combinatorial programs.  Only
-- the actual larger local carrier, never an arbitrary ambient region,
-- is assumed solid.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (normalizedMapsContractible)
import Hopf.Carriers.Induction.CarrierRestrictionData3 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData2 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData3 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementStructural2Filler as Structural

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
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module Target = Small.Target
  module Prior = Structural.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X

  localLarge2 : (p : C) → LP.TotalProgram2 (LP.Below p) (K p)
  localLarge2 p = LP.canonicalTotal2 (LP.Below p) (K p) (propK p) (LP.insideImage p)

  localLeft2 : (p : C) → SP.TotalProgram2 (SP.Below p) (K p)
  localLeft2 p = Prior.structuralTotal2 (localLarge2 p)

  localRight2 : (p : C) → SP.TotalProgram2 (SP.Below p) (K p)
  localRight2 p = SP.mapTotal2 (j p)
    (SP.canonicalTotal2 (SP.Below p) (T p) (propT p) (SP.insideImage p))

  abstract
    localProgram2 : (p : C) → localLeft2 p ≡ localRight2 p
    localProgram2 p = SP.totalProp2 (SP.Below p) (K p) (propK p) _ _

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localBefore2; localAfter2; localComparison2)
    module Lower = Prior.Solid solidK using (directFactorization2)

    interpretedLocalProgram2 : (p : C) → R.localBefore2 p ≡ R.localAfter2 p
    interpretedLocalProgram2 p =
      Lower.directFactorization2 (SP.Below p) (K p) (localLarge2 p)
      ∙ cong (Small.makePair2 (SP.Below p) (K p)) (localProgram2 p)

    abstract
      localComparisonIsProgram2 : (p : C) →
        R.localComparison2 p ≡ interpretedLocalProgram2 p
      localComparisonIsProgram2 p =
        isProp→isSet (isContr→isProp (normalizedMapsContractible
          (Target.const9 (K p) {X = X} , solidK p)
          (Small.constEnv2 (SP.Below p))))
          (R.localBefore2 p) (R.localAfter2 p)
          (R.localComparison2 p) (interpretedLocalProgram2 p)
