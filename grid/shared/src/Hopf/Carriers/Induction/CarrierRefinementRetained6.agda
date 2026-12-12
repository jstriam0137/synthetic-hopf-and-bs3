{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRefinementRetained6 where

-- A whole lower filler path is retained before adding the next cells.
-- Program cells retain their lower program/comparison lines and a free
-- program top. Normalized cells retain their free top and full square.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Foundations.InductiveIdentity as Id
import Hopf.Foundations.InductiveIdentityComposition as IdComp
import Hopf.Foundations.InductiveIdentityRight as Right
import Hopf.Foundations.InductiveIdentitySingleton as Singleton
import Hopf.Carriers.Induction.CarrierRefinementRetained6Core as Base
import Hopf.Carriers.Induction.CarrierRestrictionData6 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData6 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView6 as View
import Hopf.Carriers.Induction.CarrierRefinementExtensionData6 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained5 as Previous
import Hopf.Carriers.Induction.CarrierRefinementRetainedIdentity5 as Cached
import Hopf.Carriers.Induction.CarrierRefinementRetainedComposition5 as ActionLaws
import Hopf.Foundations.InductiveIdentityPathP as PathCast
import Hopf.Carriers.Induction.CarrierRefinementRetainedLocal5 as LocalData
import Hopf.Foundations.DependentFillerCoherence as Complete
import Hopf.Foundations.DependentRestrictionDataCellFillers as CellData
import Hopf.Foundations.NormalizedKanLineFiller as Line
import Hopf.Foundations.NormalizedKan as Kan
import Hopf.Foundations.NormalizedRestrictionDataFillerComparison as Composition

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
  open B public hiding (module Solid)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    open B.Solid solidK public

    module NormalizeAmbient (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V)
      (fillers : ProgramFillers6 U V pair) where
      mappedPair = LP.mapTotal6 {U = U} {V = V} {W = W} inclusion pair
      first = preFillers6 U V W inclusion pair (normalizeProgramFillers6 U V pair fillers)
      last = normalizeProgramFillers6 U W mappedPair
        (preProgramFillers6 U V W inclusion pair fillers)
      baseIdentity : Id.Identity {A = NormalizedBase6 U W mappedPair}
        (fst first) (fst last)
      baseIdentity = Singleton.mapEndpoint (P.preFillers5 U V W inclusion (lowerPair pair))
        (Cache.Ambient.source U V W inclusion (lowerPair pair))
        (Cache.Ambient.normal U V W inclusion (lowerPair pair) (fst (fst fillers)))
        (snd (fst fillers))
      Cells : NormalizedBase6 U W mappedPair → Type ℓ
      Cells base = (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p) →
        NormalizedCell.Filler U W mappedPair base p r u
      mappedCells : Cells (fst last)
      mappedCells = Id.cast Cells baseIdentity (snd first)
      cellIdentity : (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p) →
        Id.Identity {A = NormalizedCell.Filler U W mappedPair (fst last) p r u}
          (mappedCells p r u) (snd last p r u)
      cellIdentity p r u = Id.identity
        {A = NormalizedCell.Filler U W mappedPair (fst last) p r u}
        {x = snd last p r u}
      cellsPath : mappedCells ≡ snd last
      cellsPath i p r u = Right.rightPath (cellIdentity p r u) i
      cellsLine : (i : I) → Id.Identity (cellsPath i) (snd last)
      cellsLine i = Id.identity {x = snd last}
      certificate : Id.Identity first last
      certificate = IdComp.pairIdentity {A = NormalizedBase6 U W mappedPair}
        {B = Cells} {a = fst first} {a' = fst last}
        baseIdentity (snd first) (snd last) (cellsLine i0)

    normalizeAmbient6 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V)
      (fillers : ProgramFillers6 U V pair) →
      preFillers6 U V W inclusion pair (normalizeProgramFillers6 U V pair fillers)
      ≡ normalizeProgramFillers6 U W (LP.mapTotal6 inclusion pair)
        (preProgramFillers6 U V W inclusion pair fillers)
    normalizeAmbient6 U V W inclusion pair fillers =
      Id.identityToPath (NormalizeAmbient.certificate U V W inclusion pair fillers)

    programRestriction6 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram6 V W)
      (fillers : ProgramFillers6 V W pair) →
      SP.restrictTotal6 {U = U} {V = V} {W = W} inclusion (interpretProgramFillers6 V W pair fillers)
      ≡ interpretProgramFillers6 U W (LP.restrictTotal6 {U = U} {V = V} {W = W} inclusion pair)
        (restrictProgramFillers6 {U = U} {V = V} {W = W} inclusion pair fillers)
    programRestriction6 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    programAmbient6 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V)
      (fillers : ProgramFillers6 U V pair) →
      SP.mapTotal6 inclusion (interpretProgramFillers6 U V pair fillers)
      ≡ interpretProgramFillers6 U W (LP.mapTotal6 inclusion pair)
        (preProgramFillers6 U V W inclusion pair fillers)
    programAmbient6 U V W inclusion pair fillers = refl

    sourceRestriction6 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram6 V W) →
      restrictFillers6 {U = U} {V = V} {W = W} inclusion pair (sourceFillers6 V W pair)
      ≡ sourceFillers6 U W (LP.restrictTotal6 {U = U} {V = V} {W = W} inclusion pair)
    sourceRestriction6 {U = U} {V = V} {W = W} inclusion pair = refl

    sourceAmbient6 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V) →
      preFillers6 U V W inclusion pair (sourceFillers6 U V pair)
      ≡ sourceFillers6 U W (LP.mapTotal6 inclusion pair)
    sourceAmbient6 U V W inclusion pair = refl

    interpretationRestriction6 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram6 V W)
      (fillers : WholeFillers6 V W pair) →
      postcomposeNormalized (Target.const9 W {X = X}) (Small.constEnv6 V)
        (Small.restrictEnv6 {U = U} {V = V} inclusion) (interpretFillers6 V W pair fillers)
      ≡ interpretFillers6 U W (LP.restrictTotal6 {U = U} {V = V} {W = W} inclusion pair) (restrictFillers6 {U = U} {V = V} {W = W} inclusion pair fillers)
    interpretationRestriction6 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    interpretationAmbient6 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V)
      (fillers : WholeFillers6 U V pair) →
      strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv6 U) (interpretFillers6 U V pair fillers)
      ≡ interpretFillers6 U W (LP.mapTotal6 inclusion pair)
        (preFillers6 U V W inclusion pair fillers)
    interpretationAmbient6 U V W inclusion pair fillers = refl

    abstract
      ordinaryProgramFillers6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
        ProgramFillers6 U V pair
      ordinaryProgramFillers6 U V pair = fst (programFillersContr6 U V pair)

      comparisonFillers6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
        sourceFillers6 U V pair ≡ normalizeProgramFillers6 U V pair (ordinaryProgramFillers6 U V pair)
      comparisonFillers6 U V pair = isContr→isProp (wholeContractible6 U V pair)
        (sourceFillers6 U V pair) (normalizeProgramFillers6 U V pair (ordinaryProgramFillers6 U V pair))
