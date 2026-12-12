{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Refinement.Retained.CarrierRefinementRetained7 where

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
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetained7Core as Base
import Hopf.Carriers.Induction.CarrierRestrictionData7 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData7 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView7 as View
import Hopf.Carriers.Induction.CarrierRefinementExtensionData7 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained6 as Previous
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedIdentity6 as Cached
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedComposition6 as ActionLaws
import Hopf.Foundations.InductiveIdentityPathP as PathCast
import Hopf.Carriers.Induction.CarrierRefinementRetainedLocal6 as LocalData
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
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V)
      (fillers : ProgramFillers7 U V pair) where
      mappedPair = LP.mapTotal7 {U = U} {V = V} {W = W} inclusion pair
      first = preFillers7 U V W inclusion pair (normalizeProgramFillers7 U V pair fillers)
      last = normalizeProgramFillers7 U W mappedPair
        (preProgramFillers7 U V W inclusion pair fillers)
      baseIdentity : Id.Identity {A = NormalizedBase7 U W mappedPair}
        (fst first) (fst last)
      baseIdentity = Singleton.mapEndpoint (P.preFillers6 U V W inclusion (lowerPair pair))
        (Cache.Ambient.source U V W inclusion (lowerPair pair))
        (Cache.Ambient.normal U V W inclusion (lowerPair pair) (fst (fst fillers)))
        (snd (fst fillers))
      Cells : NormalizedBase7 U W mappedPair → Type ℓ
      Cells base = (p : C) (r : rank p ≡ 6) (u : SP.Certificate U p) →
        NormalizedCell.Filler U W mappedPair base p r u
      mappedCells : Cells (fst last)
      mappedCells = Id.cast Cells baseIdentity (snd first)
      cellIdentity : (p : C) (r : rank p ≡ 6) (u : SP.Certificate U p) →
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
      certificate = IdComp.pairIdentity {A = NormalizedBase7 U W mappedPair}
        {B = Cells} {a = fst first} {a' = fst last}
        baseIdentity (snd first) (snd last) (cellsLine i0)

    normalizeAmbient7 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V)
      (fillers : ProgramFillers7 U V pair) →
      preFillers7 U V W inclusion pair (normalizeProgramFillers7 U V pair fillers)
      ≡ normalizeProgramFillers7 U W (LP.mapTotal7 inclusion pair)
        (preProgramFillers7 U V W inclusion pair fillers)
    normalizeAmbient7 U V W inclusion pair fillers =
      Id.identityToPath (NormalizeAmbient.certificate U V W inclusion pair fillers)

    programRestriction7 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram7 V W)
      (fillers : ProgramFillers7 V W pair) →
      SP.restrictTotal7 {U = U} {V = V} {W = W} inclusion (interpretProgramFillers7 V W pair fillers)
      ≡ interpretProgramFillers7 U W (LP.restrictTotal7 {U = U} {V = V} {W = W} inclusion pair)
        (restrictProgramFillers7 {U = U} {V = V} {W = W} inclusion pair fillers)
    programRestriction7 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    programAmbient7 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V)
      (fillers : ProgramFillers7 U V pair) →
      SP.mapTotal7 inclusion (interpretProgramFillers7 U V pair fillers)
      ≡ interpretProgramFillers7 U W (LP.mapTotal7 inclusion pair)
        (preProgramFillers7 U V W inclusion pair fillers)
    programAmbient7 U V W inclusion pair fillers = refl

    sourceRestriction7 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram7 V W) →
      restrictFillers7 {U = U} {V = V} {W = W} inclusion pair (sourceFillers7 V W pair)
      ≡ sourceFillers7 U W (LP.restrictTotal7 {U = U} {V = V} {W = W} inclusion pair)
    sourceRestriction7 {U = U} {V = V} {W = W} inclusion pair = refl

    sourceAmbient7 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V) →
      preFillers7 U V W inclusion pair (sourceFillers7 U V pair)
      ≡ sourceFillers7 U W (LP.mapTotal7 inclusion pair)
    sourceAmbient7 U V W inclusion pair = refl

    interpretationRestriction7 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram7 V W)
      (fillers : WholeFillers7 V W pair) →
      postcomposeNormalized (Target.const9 W {X = X}) (Small.constEnv7 V)
        (Small.restrictEnv7 {U = U} {V = V} inclusion) (interpretFillers7 V W pair fillers)
      ≡ interpretFillers7 U W (LP.restrictTotal7 {U = U} {V = V} {W = W} inclusion pair) (restrictFillers7 {U = U} {V = V} {W = W} inclusion pair fillers)
    interpretationRestriction7 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    interpretationAmbient7 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V)
      (fillers : WholeFillers7 U V pair) →
      strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv7 U) (interpretFillers7 U V pair fillers)
      ≡ interpretFillers7 U W (LP.mapTotal7 inclusion pair)
        (preFillers7 U V W inclusion pair fillers)
    interpretationAmbient7 U V W inclusion pair fillers = refl

    abstract
      ordinaryProgramFillers7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
        ProgramFillers7 U V pair
      ordinaryProgramFillers7 U V pair = fst (programFillersContr7 U V pair)

      comparisonFillers7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
        sourceFillers7 U V pair ≡ normalizeProgramFillers7 U V pair (ordinaryProgramFillers7 U V pair)
      comparisonFillers7 U V pair = isContr→isProp (wholeContractible7 U V pair)
        (sourceFillers7 U V pair) (normalizeProgramFillers7 U V pair (ordinaryProgramFillers7 U V pair))
