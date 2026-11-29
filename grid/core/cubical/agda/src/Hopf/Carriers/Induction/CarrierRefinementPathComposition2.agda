{-# OPTIONS --safe --cubical --syntactic-equality=1 #-}
module Hopf.Carriers.Induction.CarrierRefinementPathComposition2 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComparisonSquare
import Hopf.Carriers.Induction.CarrierRestrictionData3 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData2 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData3 as Refinement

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

  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
  module Target = Small.Target

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (refine2; keep2; localBefore2; localAfter2)

    directPair2 : (U : LP.Region) (V : LP.Ambient) (pair : LP.TotalProgram2 U V) →
      NormalizedMap (Target.const9 V {X = X}) (Small.constEnv2 U)
    directPair2 U V pair =
      (λ s → R.refine2 U (Large.makeEnv2 U V pair s)) , R.keep2 U

    localLarge2 : (p : C) → LP.TotalProgram2 (LP.Below p) (K p)
    localLarge2 p = LP.canonicalTotal2 (LP.Below p) (K p) (propK p) (LP.insideImage p)

    appendLocal2 : (p : C) (V : LP.Ambient) (inclusion : LP.Inc (K p) V)
      {left : LP.TotalProgram2 (LP.Below p) V}
      (programPath : left ≡ LP.mapTotal2 inclusion (localLarge2 p))
      (comparison : R.localBefore2 p ≡ R.localAfter2 p) →
      directPair2 (LP.Below p) V left ≡ strictPrecomposeNormalized
        (Target.const9 V {X = X}) (Target.res9 inclusion {X = X})
        (Small.constEnv2 (LP.Below p)) (R.localAfter2 p)
    appendLocal2 p V inclusion programPath comparison k =
      (λ s → (cong (λ program → fst (directPair2 (LP.Below p) V program) s) programPath
        ∙ cong (λ pair → fst pair (Target.res9 inclusion {X = X} s)) comparison) k) ,
      (λ x i → normalizedComparisonLeftUnit comparison x i k)

    abstract
      appendLocalCoherence2 : (p : C) (V : LP.Ambient) (inclusion : LP.Inc (K p) V)
        {left : LP.TotalProgram2 (LP.Below p) V}
        (programPath : left ≡ LP.mapTotal2 inclusion (localLarge2 p))
        (comparison : R.localBefore2 p ≡ R.localAfter2 p) →
        appendLocal2 p V inclusion programPath comparison
        ≡ cong (directPair2 (LP.Below p) V) programPath
          ∙ cong (strictPrecomposeNormalized (Target.const9 V {X = X})
              (Target.res9 inclusion {X = X}) (Small.constEnv2 (LP.Below p))) comparison
      appendLocalCoherence2 p V inclusion programPath comparison =
        J (λ left inverse →
            appendLocal2 p V inclusion (sym inverse) comparison
            ≡ cong (directPair2 (LP.Below p) V) (sym inverse)
              ∙ cong (strictPrecomposeNormalized (Target.const9 V {X = X})
                  (Target.res9 inclusion {X = X}) (Small.constEnv2 (LP.Below p))) comparison)
          (sym (cong (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
              (Target.res9 inclusion {X = X}) (Small.constEnv2 (LP.Below p))))
                (leftUnitNormalizedPath comparison))
           ∙ lUnit (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
               (Target.res9 inclusion {X = X}) (Small.constEnv2 (LP.Below p))) comparison))
          (sym programPath)
