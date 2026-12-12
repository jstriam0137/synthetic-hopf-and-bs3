{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementRetained2 where

-- Complete rank-two program and normalized fillers, including their
-- literal source restriction and ambient actions. This is the base
-- interface for the dependent retained-filler induction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierRefinementStructural2RestrictionDataFillers as Base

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

  module B = Base.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
    using (module SP; module LP; module Small; module Target; module Solid)
  module SP = B.SP using (Region; Ambient; Include; Certificate; mapCertificate; restrictTotal2)
  module LP = B.LP using (TotalProgram2; restrictTotal2; mapTotal2)
  module Small = B.Small using (constEnv2; makePair2)
  module Target = B.Target using (const9; res9)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = B.Solid solidK
      using (ProgramFillers2; programFillersContr2; ordinaryProgramFillers2;
        preProgramFillers2; interpretProgramFillers2; normalizeProgramFillers2; module H)
    module F = P.H using (WholeFillers2; wholeContractible2; sourceFillers2;
      comparisonFillers2; preFillers2; interpretFillers2; directPair2)
    open P public
    open F public

    restrictProgramFillers2 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram2 V W) →
      ProgramFillers2 V W pair → ProgramFillers2 U W (LP.restrictTotal2 inclusion pair)
    restrictProgramFillers2 inclusion pair fillers p r u =
      fillers p r (SP.mapCertificate inclusion u)

    restrictFillers2 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram2 V W) →
      WholeFillers2 V W pair → WholeFillers2 U W (LP.restrictTotal2 inclusion pair)
    restrictFillers2 inclusion pair fillers p r u =
      fillers p r (SP.mapCertificate inclusion u)

    normalizeRestriction2 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram2 V W)
      (fillers : ProgramFillers2 V W pair) →
      restrictFillers2 inclusion pair (normalizeProgramFillers2 V W pair fillers)
      ≡ normalizeProgramFillers2 U W (LP.restrictTotal2 inclusion pair)
        (restrictProgramFillers2 inclusion pair fillers)
    normalizeRestriction2 inclusion pair fillers = refl

    normalizeAmbient2 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : B.SP.Inc V W) (pair : LP.TotalProgram2 U V)
      (fillers : ProgramFillers2 U V pair) →
      preFillers2 U V W inclusion pair (normalizeProgramFillers2 U V pair fillers)
      ≡ normalizeProgramFillers2 U W (LP.mapTotal2 inclusion pair)
        (preProgramFillers2 U V W inclusion pair fillers)
    normalizeAmbient2 U V W inclusion pair fillers = refl

    interpretSource2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      interpretFillers2 U V pair (sourceFillers2 U V pair) ≡ directPair2 U V pair
    interpretSource2 U V pair = refl
