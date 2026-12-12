{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Boundary.Canonical.RestrictionData8 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData8 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData8 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView8 as View
import Hopf.Carriers.Induction.CarrierRefinementExtensionData8 as Refinement
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetained7 as Previous
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedIdentity7 as Cached
import Hopf.Carriers.Refinement.Retained.CarrierRefinementRetainedLocal7 as LocalData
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

  module SP = Programs.Construction C D pr le weak rank ident T propT insideT
    using (Region; Ambient; Inc; Include; Certificate; Below; includeFaces;
      TotalProgram7; TotalProgram8; mapTotal7; mapTotal8; restrictTotal8; mapCertificate; program8)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (TotalProgram7; TotalProgram8; lowerProgram8; cellProgram8; cellInclusion; mapTotal7; mapTotal8; restrictTotal8)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv7; constEnv8; makePair7; makePair8; restrictEnv7; restrictEnv8)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
    using (makeEnv8)
  module Target = Small.Target using (const9; res9)
  module V8 = View.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (assemble8)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)


  lowerPair : {U : SP.Region} {V : SP.Ambient} → LP.TotalProgram8 U V → LP.TotalProgram7 U V
  lowerPair pair = fst pair , LP.lowerProgram8 (snd pair)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Cache = Cached.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (module Ambient; module Restriction)
    module P = Prior.Solid solidK
      using (ProgramFillers7; programFillersContr7; ordinaryProgramFillers7;
        preProgramFillers7; interpretProgramFillers7; normalizeProgramFillers7;
        WholeFillers7; wholeContractible7; sourceFillers7; comparisonFillers7;
        preFillers7; interpretFillers7; directPair7;
        restrictFillers7; restrictProgramFillers7)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (localComparison7; refine8; keep8)
    module Local = LocalData.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localLarge7; localRight7; localProgram7; localTailSquare7)

    NormalizedBase8 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram8 U V → Type ℓ
    NormalizedBase8 U V pair = singl (P.sourceFillers7 U V (lowerPair pair))

    normalizedBaseContr8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      isContr (NormalizedBase8 U V pair)
    normalizedBaseContr8 U V pair = isContrSingl {A = P.WholeFillers7 U V (lowerPair pair)} (P.sourceFillers7 U V (lowerPair pair))

    ProgramBase8 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram8 U V → Type ℓ
    ProgramBase8 U V pair = Σ (P.ProgramFillers7 U V (lowerPair pair)) λ data₂ →
      P.sourceFillers7 U V (lowerPair pair) ≡ P.normalizeProgramFillers7 U V (lowerPair pair) data₂

    programBaseContr8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      isContr (ProgramBase8 U V pair)
    programBaseContr8 U V pair = isContrΣ (P.programFillersContr7 U V (lowerPair pair)) λ data₂ →
      isContr→isContrPath (P.wholeContractible7 U V (lowerPair pair)) _ _

    normalizeBase8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      ProgramBase8 U V pair → NormalizedBase8 U V pair
    normalizeBase8 U V pair base =
      P.normalizeProgramFillers7 U V (lowerPair pair) (fst base) , snd base

    module ProgramCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V)
      (base : ProgramBase8 U V pair) (p : C) (r : rank p ≡ 7) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram8 (snd pair) p r u
      first = P.restrictProgramFillers7 (SP.includeFaces u) (lowerPair pair) (fst base)
      last = P.preProgramFillers7 (SP.Below p) (K p) V inclusion (Local.localLarge7 p)
        (P.ordinaryProgramFillers7 (SP.Below p) (K p) (Local.localLarge7 p))
      firstComparison = Cache.Restriction.comparison {U = SP.Below p} {V = U} {W = V}
        (SP.includeFaces u) (lowerPair pair) (fst base) (snd base)
      lastComparison = Cache.Ambient.comparison (SP.Below p) (K p) V inclusion (Local.localLarge7 p)
        (P.ordinaryProgramFillers7 (SP.Below p) (K p) (Local.localLarge7 p))
        (P.comparisonFillers7 (SP.Below p) (K p) (Local.localLarge7 p))
      module D = CellData.Cell
        (λ i → P.ProgramFillers7 (SP.Below p) V (path i))
        (λ i → P.WholeFillers7 (SP.Below p) V (path i))
        (λ i → P.programFillersContr7 (SP.Below p) V (path i))
        (λ i → P.wholeContractible7 (SP.Below p) V (path i))
        (λ i → P.normalizeProgramFillers7 (SP.Below p) V (path i))
        (λ i → P.sourceFillers7 (SP.Below p) V (path i))
        first last firstComparison lastComparison
        (SP.TotalProgram7 (SP.Below p) V)
        (λ i → P.interpretProgramFillers7 (SP.Below p) V (path i))
        (SP.mapTotal7 inclusion (Local.localRight7 p))
        (cong (SP.mapTotal7 inclusion) (Local.localProgram7 p))
        using (Data; contractible; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      open D public

    ProgramFillers8 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram8 U V → Type ℓ
    ProgramFillers8 U V pair = Σ (ProgramBase8 U V pair) λ base →
      (p : C) (r : rank p ≡ 7) (u : SP.Certificate U p) → ProgramCell.Data U V pair base p r u

    programFillersContr8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      isContr (ProgramFillers8 U V pair)
    programFillersContr8 U V pair = isContrΣ (programBaseContr8 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → ProgramCell.contractible U V pair base p r u

    interpretProgramFillers8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      ProgramFillers8 U V pair → SP.TotalProgram8 U V
    interpretProgramFillers8 U V pair data₃ =
      fst lowerProgram , SP.program8 (snd lowerProgram)
        (λ p r u → ProgramCell.top U V pair (fst data₃) p r u (snd data₃ p r u))
      where
      lowerProgram = P.interpretProgramFillers7 U V (lowerPair pair) (fst (fst data₃))

    module NormalizedCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V)
      (base : NormalizedBase8 U V pair) (p : C) (r : rank p ≡ 7) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram8 (snd pair) p r u
      left : I → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv7 (SP.Below p))
      left i = postcomposeNormalized (Target.const9 V {X = X}) (Small.constEnv7 U)
        (Small.restrictEnv7 (SP.includeFaces u))
        (P.interpretFillers7 U V (lowerPair pair) (snd base i))
      right = Small.makePair7 (SP.Below p) V (SP.mapTotal7 inclusion (Local.localRight7 p))
      bottom : left i0 ≡ right
      bottom = Kan.Structure.concatenate (Target.const9 V {X = X}) (Small.constEnv7 (SP.Below p))
        (cong (P.directPair7 (SP.Below p) V) path)
        (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv7 (SP.Below p)))
          (R.localComparison7 p))
      module D = Complete.Complete (λ i → left i ≡ right) bottom
        using (Filler; contractible)
      open D public

    WholeFillers8 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram8 U V → Type ℓ
    WholeFillers8 U V pair = Σ (NormalizedBase8 U V pair) λ base →
      (p : C) (r : rank p ≡ 7) (u : SP.Certificate U p) → NormalizedCell.Filler U V pair base p r u

    wholeContractible8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      isContr (WholeFillers8 U V pair)
    wholeContractible8 U V pair = isContrΣ (normalizedBaseContr8 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → NormalizedCell.contractible U V pair base p r u

    sourceFillers8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) → WholeFillers8 U V pair
    sourceFillers8 U V pair =
      (P.sourceFillers7 U V (lowerPair pair) , refl) ,
      (λ p r u → NormalizedCell.bottom U V pair (P.sourceFillers7 U V (lowerPair pair) , refl) p r u ,
        (λ i → NormalizedCell.bottom U V pair (P.sourceFillers7 U V (lowerPair pair) , refl) p r u))

    interpretFillers8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      WholeFillers8 U V pair → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv8 U)
    interpretFillers8 U V pair fillers = V8.assemble8 (Target.const9 V {X = X}) U
      (P.interpretFillers7 U V (lowerPair pair) (fst (fst fillers)) ,
       (λ p r u → fst (snd fillers p r u)))

    module NormalizeCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V)
      (base : ProgramBase8 U V pair) (p : C) (r : rank p ≡ 7) (u : SP.Certificate U p)
      (cell : ProgramCell.Data U V pair base p r u) where
      module C = ProgramCell U V pair base p r u
        using (path; inclusion; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      pre : NormalizedMap (Target.const9 (K p) {X = X}) (Small.constEnv7 (SP.Below p)) →
        NormalizedMap (Target.const9 V {X = X}) (Small.constEnv7 (SP.Below p))
      pre = strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 C.inclusion {X = X}) (Small.constEnv7 (SP.Below p))
      programLine : I → SP.TotalProgram7 (SP.Below p) V
      programLine i = P.interpretProgramFillers7 (SP.Below p) V (C.path i)
        (C.lowerProgramLine cell i)
      lowerSquare : (i : I) → P.directPair7 (SP.Below p) V (C.path i)
        ≡ Small.makePair7 (SP.Below p) V (programLine i)
      lowerSquare i k = P.interpretFillers7 (SP.Below p) V (C.path i)
        (C.lowerComparisonLine cell i k)
      filler : NormalizedCell.Filler U V pair (normalizeBase8 U V pair base) p r u
      filler = cong (Small.makePair7 (SP.Below p) V) (C.top cell) ,
        Line.Structure.comparison (Target.const9 V {X = X}) (Small.constEnv7 (SP.Below p))
          (λ i → P.directPair7 (SP.Below p) V (C.path i)) programLine
          (Small.makePair7 (SP.Below p) V) lowerSquare
          (cong (SP.mapTotal7 C.inclusion) (Local.localProgram7 p))
          (C.compositionFiller cell)
          (cong pre (R.localComparison7 p)) (λ i k → pre (Local.localTailSquare7 p i k))

    normalizeProgramFillers8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      ProgramFillers8 U V pair → WholeFillers8 U V pair
    normalizeProgramFillers8 U V pair fillers = normalizeBase8 U V pair (fst fillers) ,
      (λ p r u → NormalizeCell.filler U V pair (fst fillers) p r u (snd fillers p r u))

    interpretNormalize8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V)
      (fillers : ProgramFillers8 U V pair) →
      interpretFillers8 U V pair (normalizeProgramFillers8 U V pair fillers)
      ≡ Small.makePair8 U V (interpretProgramFillers8 U V pair fillers)
    interpretNormalize8 U V pair fillers = refl

    directPair8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      NormalizedMap (Target.const9 V {X = X}) (Small.constEnv8 U)
    directPair8 U V pair =
      (λ s → R.refine8 U (Large.makeEnv8 U V pair s)) , R.keep8 U

    interpretSource8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
      interpretFillers8 U V pair (sourceFillers8 U V pair) ≡ directPair8 U V pair
    interpretSource8 U V pair = refl

    directFactorization8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V)
      (fillers : ProgramFillers8 U V pair) →
      directPair8 U V pair ≡ Small.makePair8 U V (interpretProgramFillers8 U V pair fillers)
    directFactorization8 U V pair fillers = cong (interpretFillers8 U V pair)
      (isContr→isProp (wholeContractible8 U V pair)
        (sourceFillers8 U V pair) (normalizeProgramFillers8 U V pair fillers))

    abstract
      ordinaryProgramFillers8 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram8 U V) →
        ProgramFillers8 U V pair
      ordinaryProgramFillers8 U V pair = fst (programFillersContr8 U V pair)
