{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Refinement.Retained.CarrierRefinementRetained7Core where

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

  module SP = Programs.Construction C D pr le weak rank ident T propT insideT
    using (Region; Ambient; Inc; Include; Certificate; Below; includeFaces;
      TotalProgram6; TotalProgram7; mapTotal6; mapTotal7; restrictTotal7; mapCertificate; program7)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (TotalProgram6; TotalProgram7; lowerProgram7; cellProgram7; cellInclusion; mapTotal6; mapTotal7; restrictTotal7)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv6; constEnv7; makePair6; makePair7; restrictEnv6; restrictEnv7)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
    using (makeEnv7)
  module Target = Small.Target using (const9; res9)
  module V7 = View.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (assemble7)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)


  lowerPair : {U : SP.Region} {V : SP.Ambient} → LP.TotalProgram7 U V → LP.TotalProgram6 U V
  lowerPair pair = fst pair , LP.lowerProgram7 (snd pair)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Cache = Cached.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (module Ambient; module Restriction)
    module Actions = ActionLaws.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (module Composition; module SourceAmbient)
    module P = Prior.Solid solidK
      using (ProgramFillers6; programFillersContr6; ordinaryProgramFillers6;
        preProgramFillers6; interpretProgramFillers6; normalizeProgramFillers6;
        WholeFillers6; wholeContractible6; sourceFillers6; comparisonFillers6;
        preFillers6; interpretFillers6; directPair6;
        restrictFillers6; restrictProgramFillers6)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (localComparison6; refine7; keep7)
    module Local = LocalData.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localLarge6; localRight6; localProgram6; localTailSquare6)

    NormalizedBase7 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram7 U V → Type ℓ
    NormalizedBase7 U V pair = singl (P.sourceFillers6 U V (lowerPair pair))

    normalizedBaseContr7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      isContr (NormalizedBase7 U V pair)
    normalizedBaseContr7 U V pair = isContrSingl {A = P.WholeFillers6 U V (lowerPair pair)} (P.sourceFillers6 U V (lowerPair pair))

    ProgramBase7 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram7 U V → Type ℓ
    ProgramBase7 U V pair = Σ (P.ProgramFillers6 U V (lowerPair pair)) λ data₂ →
      P.sourceFillers6 U V (lowerPair pair) ≡ P.normalizeProgramFillers6 U V (lowerPair pair) data₂

    programBaseContr7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      isContr (ProgramBase7 U V pair)
    programBaseContr7 U V pair = isContrΣ (P.programFillersContr6 U V (lowerPair pair)) λ data₂ →
      isContr→isContrPath (P.wholeContractible6 U V (lowerPair pair)) _ _

    normalizeBase7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      ProgramBase7 U V pair → NormalizedBase7 U V pair
    normalizeBase7 U V pair base =
      P.normalizeProgramFillers6 U V (lowerPair pair) (fst base) , snd base

    module ProgramCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V)
      (base : ProgramBase7 U V pair) (p : C) (r : rank p ≡ 6) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram7 (snd pair) p r u
      first = P.restrictProgramFillers6 (SP.includeFaces u) (lowerPair pair) (fst base)
      last = P.preProgramFillers6 (SP.Below p) (K p) V inclusion (Local.localLarge6 p)
        (P.ordinaryProgramFillers6 (SP.Below p) (K p) (Local.localLarge6 p))
      firstComparison = Cache.Restriction.comparison {U = SP.Below p} {V = U} {W = V}
        (SP.includeFaces u) (lowerPair pair) (fst base) (snd base)
      lastComparison = Cache.Ambient.comparison (SP.Below p) (K p) V inclusion (Local.localLarge6 p)
        (P.ordinaryProgramFillers6 (SP.Below p) (K p) (Local.localLarge6 p))
        (P.comparisonFillers6 (SP.Below p) (K p) (Local.localLarge6 p))
      module D = CellData.Cell
        (λ i → P.ProgramFillers6 (SP.Below p) V (path i))
        (λ i → P.WholeFillers6 (SP.Below p) V (path i))
        (λ i → P.programFillersContr6 (SP.Below p) V (path i))
        (λ i → P.wholeContractible6 (SP.Below p) V (path i))
        (λ i → P.normalizeProgramFillers6 (SP.Below p) V (path i))
        (λ i → P.sourceFillers6 (SP.Below p) V (path i))
        first last firstComparison lastComparison
        (SP.TotalProgram6 (SP.Below p) V)
        (λ i → P.interpretProgramFillers6 (SP.Below p) V (path i))
        (SP.mapTotal6 inclusion (Local.localRight6 p))
        (cong (SP.mapTotal6 inclusion) (Local.localProgram6 p))
        using (Data; contractible; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      open D public

    ProgramFillers7 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram7 U V → Type ℓ
    ProgramFillers7 U V pair = Σ (ProgramBase7 U V pair) λ base →
      (p : C) (r : rank p ≡ 6) (u : SP.Certificate U p) → ProgramCell.Data U V pair base p r u

    programFillersContr7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      isContr (ProgramFillers7 U V pair)
    programFillersContr7 U V pair = isContrΣ (programBaseContr7 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → ProgramCell.contractible U V pair base p r u

    interpretProgramFillers7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      ProgramFillers7 U V pair → SP.TotalProgram7 U V
    interpretProgramFillers7 U V pair data₃ =
      fst lowerProgram , SP.program7 (snd lowerProgram)
        (λ p r u → ProgramCell.top U V pair (fst data₃) p r u (snd data₃ p r u))
      where
      lowerProgram = P.interpretProgramFillers6 U V (lowerPair pair) (fst (fst data₃))

    module NormalizedCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V)
      (base : NormalizedBase7 U V pair) (p : C) (r : rank p ≡ 6) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram7 (snd pair) p r u
      left : I → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv6 (SP.Below p))
      left i = postcomposeNormalized (Target.const9 V {X = X}) (Small.constEnv6 U)
        (Small.restrictEnv6 (SP.includeFaces u))
        (P.interpretFillers6 U V (lowerPair pair) (snd base i))
      right = Small.makePair6 (SP.Below p) V (SP.mapTotal6 inclusion (Local.localRight6 p))
      bottom : left i0 ≡ right
      bottom = Kan.Structure.concatenate (Target.const9 V {X = X}) (Small.constEnv6 (SP.Below p))
        (cong (P.directPair6 (SP.Below p) V) path)
        (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv6 (SP.Below p)))
          (R.localComparison6 p))
      module D = Complete.Complete (λ i → left i ≡ right) bottom
        using (Filler; contractible)
      open D public

    WholeFillers7 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram7 U V → Type ℓ
    WholeFillers7 U V pair = Σ (NormalizedBase7 U V pair) λ base →
      (p : C) (r : rank p ≡ 6) (u : SP.Certificate U p) → NormalizedCell.Filler U V pair base p r u

    wholeContractible7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      isContr (WholeFillers7 U V pair)
    wholeContractible7 U V pair = isContrΣ (normalizedBaseContr7 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → NormalizedCell.contractible U V pair base p r u

    sourceFillers7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) → WholeFillers7 U V pair
    sourceFillers7 U V pair =
      (P.sourceFillers6 U V (lowerPair pair) , refl) ,
      (λ p r u → NormalizedCell.bottom U V pair (P.sourceFillers6 U V (lowerPair pair) , refl) p r u ,
        (λ i → NormalizedCell.bottom U V pair (P.sourceFillers6 U V (lowerPair pair) , refl) p r u))

    interpretFillers7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      WholeFillers7 U V pair → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv7 U)
    interpretFillers7 U V pair fillers = V7.assemble7 (Target.const9 V {X = X}) U
      (P.interpretFillers6 U V (lowerPair pair) (fst (fst fillers)) ,
       (λ p r u → fst (snd fillers p r u)))

    module NormalizeCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V)
      (base : ProgramBase7 U V pair) (p : C) (r : rank p ≡ 6) (u : SP.Certificate U p)
      (cell : ProgramCell.Data U V pair base p r u) where
      module C = ProgramCell U V pair base p r u
        using (path; inclusion; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      pre : NormalizedMap (Target.const9 (K p) {X = X}) (Small.constEnv6 (SP.Below p)) →
        NormalizedMap (Target.const9 V {X = X}) (Small.constEnv6 (SP.Below p))
      pre = strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 C.inclusion {X = X}) (Small.constEnv6 (SP.Below p))
      programLine : I → SP.TotalProgram6 (SP.Below p) V
      programLine i = P.interpretProgramFillers6 (SP.Below p) V (C.path i)
        (C.lowerProgramLine cell i)
      lowerSquare : (i : I) → P.directPair6 (SP.Below p) V (C.path i)
        ≡ Small.makePair6 (SP.Below p) V (programLine i)
      lowerSquare i k = P.interpretFillers6 (SP.Below p) V (C.path i)
        (C.lowerComparisonLine cell i k)
      filler : NormalizedCell.Filler U V pair (normalizeBase7 U V pair base) p r u
      filler = cong (Small.makePair6 (SP.Below p) V) (C.top cell) ,
        Line.Structure.comparison (Target.const9 V {X = X}) (Small.constEnv6 (SP.Below p))
          (λ i → P.directPair6 (SP.Below p) V (C.path i)) programLine
          (Small.makePair6 (SP.Below p) V) lowerSquare
          (cong (SP.mapTotal6 C.inclusion) (Local.localProgram6 p))
          (C.compositionFiller cell)
          (cong pre (R.localComparison6 p)) (λ i k → pre (Local.localTailSquare6 p i k))

    normalizeProgramFillers7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      ProgramFillers7 U V pair → WholeFillers7 U V pair
    normalizeProgramFillers7 U V pair fillers = normalizeBase7 U V pair (fst fillers) ,
      (λ p r u → NormalizeCell.filler U V pair (fst fillers) p r u (snd fillers p r u))

    interpretNormalize7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V)
      (fillers : ProgramFillers7 U V pair) →
      interpretFillers7 U V pair (normalizeProgramFillers7 U V pair fillers)
      ≡ Small.makePair7 U V (interpretProgramFillers7 U V pair fillers)
    interpretNormalize7 U V pair fillers = refl

    directPair7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      NormalizedMap (Target.const9 V {X = X}) (Small.constEnv7 U)
    directPair7 U V pair =
      (λ s → R.refine7 U (Large.makeEnv7 U V pair s)) , R.keep7 U

    interpretSource7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V) →
      interpretFillers7 U V pair (sourceFillers7 U V pair) ≡ directPair7 U V pair
    interpretSource7 U V pair = refl

    directFactorization7 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram7 U V)
      (fillers : ProgramFillers7 U V pair) →
      directPair7 U V pair ≡ Small.makePair7 U V (interpretProgramFillers7 U V pair fillers)
    directFactorization7 U V pair fillers = cong (interpretFillers7 U V pair)
      (isContr→isProp (wholeContractible7 U V pair)
        (sourceFillers7 U V pair) (normalizeProgramFillers7 U V pair fillers))

    restrictNormalizedBase7 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram7 V W) →
      NormalizedBase7 V W pair → NormalizedBase7 U W (LP.restrictTotal7 {U = U} {V = V} {W = W} inclusion pair)
    restrictNormalizedBase7 {U = U} {V = V} {W = W} inclusion pair base =
      P.restrictFillers6 {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) ,
      Cache.Restriction.anyComparison {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) (snd base)

    restrictFillers7 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram7 V W) →
      WholeFillers7 V W pair → WholeFillers7 U W (LP.restrictTotal7 {U = U} {V = V} {W = W} inclusion pair)
    restrictFillers7 {U = U} {V = V} {W = W} inclusion pair fillers = restrictNormalizedBase7 {U = U} {V = V} {W = W} inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate {U = U} {V = V} inclusion u))

    restrictProgramBase7 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram7 V W) →
      ProgramBase7 V W pair → ProgramBase7 U W (LP.restrictTotal7 {U = U} {V = V} {W = W} inclusion pair)
    restrictProgramBase7 {U = U} {V = V} {W = W} inclusion pair base =
      P.restrictProgramFillers6 {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) ,
      Cache.Restriction.comparison {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) (snd base)

    restrictProgramFillers7 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram7 V W) →
      ProgramFillers7 V W pair → ProgramFillers7 U W (LP.restrictTotal7 {U = U} {V = V} {W = W} inclusion pair)
    restrictProgramFillers7 {U = U} {V = V} {W = W} inclusion pair fillers = restrictProgramBase7 {U = U} {V = V} {W = W} inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate {U = U} {V = V} inclusion u))

    normalizeRestriction7 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram7 V W)
      (fillers : ProgramFillers7 V W pair) →
      restrictFillers7 {U = U} {V = V} {W = W} inclusion pair (normalizeProgramFillers7 V W pair fillers)
      ≡ normalizeProgramFillers7 U W (LP.restrictTotal7 {U = U} {V = V} {W = W} inclusion pair)
        (restrictProgramFillers7 {U = U} {V = V} {W = W} inclusion pair fillers)
    normalizeRestriction7 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    preNormalizedBase7 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V) →
      NormalizedBase7 U V pair → NormalizedBase7 U W (LP.mapTotal7 inclusion pair)
    preNormalizedBase7 U V W inclusion pair base =
      P.preFillers6 U V W inclusion (lowerPair pair) (fst base) ,
      Cache.Ambient.anyComparison U V W inclusion (lowerPair pair) (fst base) (snd base)

    preFillers7 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V) →
      WholeFillers7 U V pair → WholeFillers7 U W (LP.mapTotal7 inclusion pair)
    preFillers7 U V W inclusion pair fillers = preNormalizedBase7 U V W inclusion pair (fst fillers) ,
      (λ p r u → cong (pre p) (fst (snd fillers p r u)) ,
        (λ i → cong (pre p) (snd (snd fillers p r u) i)))
      where
      pre : (p : C) → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv6 (SP.Below p)) →
        NormalizedMap (Target.const9 W {X = X}) (Small.constEnv6 (SP.Below p))
      pre p = strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv6 (SP.Below p))

    preProgramBase7 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V) →
      ProgramBase7 U V pair → ProgramBase7 U W (LP.mapTotal7 inclusion pair)
    preProgramBase7 U V W inclusion pair base =
      P.preProgramFillers6 U V W inclusion (lowerPair pair) (fst base) ,
      Cache.Ambient.comparison U V W inclusion (lowerPair pair) (fst base) (snd base)

    module MappedProgramCell (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V)
      (fillers : ProgramFillers7 U V pair)
      (p : C) (r : rank p ≡ 6) (u : SP.Certificate U p) where
      path = LP.cellProgram7 (snd pair) p r u
      cell = snd fillers p r u
      newPair = LP.mapTotal7 {U = U} {V = V} {W = W} inclusion pair
      newBase = preProgramBase7 U V W inclusion pair (fst fillers)
      Family : I → Type ℓ
      Family i = P.ProgramFillers6 (SP.Below p) W
        (LP.mapTotal6 {U = SP.Below p} {V = V} {W = W} inclusion (path i))
      rawLine : (i : I) → Family i
      rawLine i = P.preProgramFillers6 (SP.Below p) V W inclusion (path i) (fst cell i)
      mappedLine : PathP Family
        (ProgramCell.first U W newPair newBase p r u)
        (ProgramCell.last U W newPair newBase p r u)
      mappedLine = PathCast.cast {A = Family}
        {a = rawLine i0} {a' = ProgramCell.first U W newPair newBase p r u}
        {b = rawLine i1} {b' = ProgramCell.last U W newPair newBase p r u}
        (Actions.SourceAmbient.program {U = SP.Below p} {V = U} V W
          (SP.includeFaces u) inclusion (lowerPair pair) (fst (fst fillers)))
        (Actions.Composition.program (SP.Below p) (K p) V W
          (LP.cellInclusion (fst pair) u) inclusion (Local.localLarge6 p)
          (P.ordinaryProgramFillers6 (SP.Below p) (K p) (Local.localLarge6 p)))
        (λ i → rawLine i)

      ComparisonFamily : I → Type ℓ
      ComparisonFamily i =
        P.sourceFillers6 (SP.Below p) W (LP.mapTotal6 {U = SP.Below p} {V = V} {W = W} inclusion (path i))
        ≡ P.normalizeProgramFillers6 (SP.Below p) W
          (LP.mapTotal6 {U = SP.Below p} {V = V} {W = W} inclusion (path i)) (mappedLine i)
      rawComparison : (i : I) → ComparisonFamily i
      rawComparison i = Cache.Ambient.comparison (SP.Below p) V W inclusion (path i)
        (fst cell i) (fst (snd cell) i)
      mappedComparison : PathP ComparisonFamily
        (ProgramCell.firstComparison U W newPair newBase p r u)
        (ProgramCell.lastComparison U W newPair newBase p r u)
      mappedComparison = PathCast.cast {A = ComparisonFamily}
        {a = rawComparison i0} {a' = ProgramCell.firstComparison U W newPair newBase p r u}
        {b = rawComparison i1} {b' = ProgramCell.lastComparison U W newPair newBase p r u}
        (Actions.SourceAmbient.comparison {U = SP.Below p} {V = U} V W
          (SP.includeFaces u) inclusion (lowerPair pair) (fst (fst fillers)) (snd (fst fillers)))
        (Actions.Composition.comparison (SP.Below p) (K p) V W
          (LP.cellInclusion (fst pair) u) inclusion (Local.localLarge6 p)
          (P.ordinaryProgramFillers6 (SP.Below p) (K p) (Local.localLarge6 p))
          (P.comparisonFillers6 (SP.Below p) (K p) (Local.localLarge6 p)))
        (λ i → rawComparison i)

      result : ProgramCell.Data U W newPair newBase p r u
      result = mappedLine , mappedComparison ,
        Composition.mapFiller (SP.mapTotal6 {U = SP.Below p} {V = V} {W = W} inclusion)
          (snd (snd cell))

    preProgramFillers7 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram7 U V) →
      ProgramFillers7 U V pair → ProgramFillers7 U W (LP.mapTotal7 inclusion pair)
    preProgramFillers7 U V W inclusion pair fillers = preProgramBase7 U V W inclusion pair (fst fillers) ,
      (λ p r u → MappedProgramCell.result U V W inclusion pair fillers p r u)

