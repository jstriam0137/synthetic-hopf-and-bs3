{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Canonical.Canonical8 where

-- Interpret a path in the complete retained filler space, and only then
-- align its pure target program with the requested canonical program.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
import Hopf.Cochains.NeutralPathExport as Paths
open import Hopf.Foundations.NormalizedAssociativity using (strictPrecomposeAsComposition)
import Hopf.Carriers.Induction.CarrierRestrictionData8 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData8 as Environments
import Hopf.Carriers.Induction.CarrierRefinementExtensionData8 as Refinement
import Hopf.Carriers.Boundary.Canonical.RestrictionData8 as Retained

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
    using (Region; Ambient; TotalProgram8; totalProp8)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (TotalProgram8)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv8; makePair8)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
    using (constEnv8; makeEnv8; makePair8)
  module Target = Small.Target using (const9)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (refine8; keep8; pair8)
    module F = Retained.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (ProgramFillers8; ordinaryProgramFillers8; interpretProgramFillers8; directPair8; directFactorization8)

    module At (U : SP.Region) (V : SP.Ambient) (propV : (d : D) → isProp (V d))
      (large : LP.TotalProgram8 U V) (small : SP.TotalProgram8 U V) where
      unit = Target.const9 V {X = X}
      Out = NormalizedMap unit (Small.constEnv8 U)
      selection : F.ProgramFillers8 U V large
      selection = F.ordinaryProgramFillers8 U V large
      interpreted : SP.TotalProgram8 U V
      interpreted = F.interpretProgramFillers8 U V large selection
      start direct finish : Out
      start = composeNormalized unit (Large.constEnv8 U) (Small.constEnv8 U)
        (Large.makePair8 U V large) (R.pair8 U)
      direct = F.directPair8 U V large
      finish = Small.makePair8 U V small

      abstract
        changeUnit : (x : X) → snd start x ≡ snd direct x
        changeUnit x = sym (rUnit (R.keep8 U x))

      normalize : start ≡ direct
      normalize i = fst direct , λ x → changeUnit x i

      module Program = Paths.Through {A = SP.TotalProgram8 U V} {B = Out}
        (Small.makePair8 U V) interpreted small direct
        (F.directFactorization8 U V large selection)
        (SP.totalProp8 U V propV interpreted small)

      abstract
        factorization : start ≡ finish
        factorization = _∙_ {x = start} {y = direct} {z = finish} normalize Program.comparison

    open At public using () renaming (factorization to factorization8)
