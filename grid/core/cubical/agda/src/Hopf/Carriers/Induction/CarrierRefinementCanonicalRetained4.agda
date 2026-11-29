{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementCanonicalRetained4 where

-- Interpret a path in the complete retained filler space, and only then
-- align its pure target program with the requested canonical program.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
import Hopf.Carriers.Induction.CarrierRestrictionData4 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData4 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData4 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained4 as Retained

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
    using (Region; Ambient; TotalProgram4; totalProp4)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (TotalProgram4)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv4; makePair4)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
    using (constEnv4; makeEnv4; makePair4)
  module Target = Small.Target using (const9)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (refine4; keep4; pair4)
    module F = Retained.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (ordinaryProgramFillers4; interpretProgramFillers4; directFactorization4)

    factorization4 : (U : SP.Region) (V : SP.Ambient)
      (propV : (d : D) → isProp (V d))
      (largeProgram : LP.TotalProgram4 U V) (smallProgram : SP.TotalProgram4 U V) →
      composeNormalized (Target.const9 V {X = X}) (Large.constEnv4 U) (Small.constEnv4 U)
        (Large.makePair4 U V largeProgram) (R.pair4 U)
      ≡ Small.makePair4 U V smallProgram
    factorization4 U V propV largeProgram smallProgram =
      (λ i → (λ s → R.refine4 U (Large.makeEnv4 U V largeProgram s)) ,
        (λ x → sym (rUnit (R.keep4 U x)) i))
      ∙ F.directFactorization4 U V largeProgram (F.ordinaryProgramFillers4 U V largeProgram)
      ∙ cong (Small.makePair4 U V)
          (SP.totalProp4 U V propV
            (F.interpretProgramFillers4 U V largeProgram (F.ordinaryProgramFillers4 U V largeProgram))
            smallProgram)
