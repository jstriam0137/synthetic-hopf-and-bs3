{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRefinementRetained6Core where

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

  module SP = Programs.Construction C D pr le weak rank ident T propT insideT
    using (Region; Ambient; Inc; Include; Certificate; Below; includeFaces;
      TotalProgram5; TotalProgram6; mapTotal5; mapTotal6; restrictTotal6; mapCertificate; program6)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (TotalProgram5; TotalProgram6; lowerProgram6; cellProgram6; cellInclusion; mapTotal5; mapTotal6; restrictTotal6)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv5; constEnv6; makePair5; makePair6; restrictEnv5; restrictEnv6)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
    using (makeEnv6)
  module Target = Small.Target using (const9; res9)
  module V6 = View.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (assemble6)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)


  lowerPair : {U : SP.Region} {V : SP.Ambient} → LP.TotalProgram6 U V → LP.TotalProgram5 U V
  lowerPair pair = fst pair , LP.lowerProgram6 (snd pair)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Cache = Cached.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (module Ambient; module Restriction)
    module Actions = ActionLaws.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (module Composition; module SourceAmbient)
    module P = Prior.Solid solidK
      using (ProgramFillers5; programFillersContr5; ordinaryProgramFillers5;
        preProgramFillers5; interpretProgramFillers5; normalizeProgramFillers5;
        WholeFillers5; wholeContractible5; sourceFillers5; comparisonFillers5;
        preFillers5; interpretFillers5; directPair5;
        restrictFillers5; restrictProgramFillers5)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (localComparison5; refine6; keep6)
    module Local = LocalData.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localLarge5; localRight5; localProgram5; localTailSquare5)

    NormalizedBase6 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram6 U V → Type ℓ
    NormalizedBase6 U V pair = singl (P.sourceFillers5 U V (lowerPair pair))

    normalizedBaseContr6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      isContr (NormalizedBase6 U V pair)
    normalizedBaseContr6 U V pair = isContrSingl {A = P.WholeFillers5 U V (lowerPair pair)} (P.sourceFillers5 U V (lowerPair pair))

    ProgramBase6 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram6 U V → Type ℓ
    ProgramBase6 U V pair = Σ (P.ProgramFillers5 U V (lowerPair pair)) λ data₂ →
      P.sourceFillers5 U V (lowerPair pair) ≡ P.normalizeProgramFillers5 U V (lowerPair pair) data₂

    programBaseContr6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      isContr (ProgramBase6 U V pair)
    programBaseContr6 U V pair = isContrΣ (P.programFillersContr5 U V (lowerPair pair)) λ data₂ →
      isContr→isContrPath (P.wholeContractible5 U V (lowerPair pair)) _ _

    normalizeBase6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      ProgramBase6 U V pair → NormalizedBase6 U V pair
    normalizeBase6 U V pair base =
      P.normalizeProgramFillers5 U V (lowerPair pair) (fst base) , snd base

    module ProgramCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V)
      (base : ProgramBase6 U V pair) (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram6 (snd pair) p r u
      first = P.restrictProgramFillers5 (SP.includeFaces u) (lowerPair pair) (fst base)
      last = P.preProgramFillers5 (SP.Below p) (K p) V inclusion (Local.localLarge5 p)
        (P.ordinaryProgramFillers5 (SP.Below p) (K p) (Local.localLarge5 p))
      firstComparison = Cache.Restriction.comparison {U = SP.Below p} {V = U} {W = V}
        (SP.includeFaces u) (lowerPair pair) (fst base) (snd base)
      lastComparison = Cache.Ambient.comparison (SP.Below p) (K p) V inclusion (Local.localLarge5 p)
        (P.ordinaryProgramFillers5 (SP.Below p) (K p) (Local.localLarge5 p))
        (P.comparisonFillers5 (SP.Below p) (K p) (Local.localLarge5 p))
      module D = CellData.Cell
        (λ i → P.ProgramFillers5 (SP.Below p) V (path i))
        (λ i → P.WholeFillers5 (SP.Below p) V (path i))
        (λ i → P.programFillersContr5 (SP.Below p) V (path i))
        (λ i → P.wholeContractible5 (SP.Below p) V (path i))
        (λ i → P.normalizeProgramFillers5 (SP.Below p) V (path i))
        (λ i → P.sourceFillers5 (SP.Below p) V (path i))
        first last firstComparison lastComparison
        (SP.TotalProgram5 (SP.Below p) V)
        (λ i → P.interpretProgramFillers5 (SP.Below p) V (path i))
        (SP.mapTotal5 inclusion (Local.localRight5 p))
        (cong (SP.mapTotal5 inclusion) (Local.localProgram5 p))
        using (Data; contractible; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      open D public

    ProgramFillers6 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram6 U V → Type ℓ
    ProgramFillers6 U V pair = Σ (ProgramBase6 U V pair) λ base →
      (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p) → ProgramCell.Data U V pair base p r u

    programFillersContr6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      isContr (ProgramFillers6 U V pair)
    programFillersContr6 U V pair = isContrΣ (programBaseContr6 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → ProgramCell.contractible U V pair base p r u

    interpretProgramFillers6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      ProgramFillers6 U V pair → SP.TotalProgram6 U V
    interpretProgramFillers6 U V pair data₃ =
      fst lowerProgram , SP.program6 (snd lowerProgram)
        (λ p r u → ProgramCell.top U V pair (fst data₃) p r u (snd data₃ p r u))
      where
      lowerProgram = P.interpretProgramFillers5 U V (lowerPair pair) (fst (fst data₃))

    module NormalizedCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V)
      (base : NormalizedBase6 U V pair) (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram6 (snd pair) p r u
      left : I → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv5 (SP.Below p))
      left i = postcomposeNormalized (Target.const9 V {X = X}) (Small.constEnv5 U)
        (Small.restrictEnv5 (SP.includeFaces u))
        (P.interpretFillers5 U V (lowerPair pair) (snd base i))
      right = Small.makePair5 (SP.Below p) V (SP.mapTotal5 inclusion (Local.localRight5 p))
      bottom : left i0 ≡ right
      bottom = Kan.Structure.concatenate (Target.const9 V {X = X}) (Small.constEnv5 (SP.Below p))
        (cong (P.directPair5 (SP.Below p) V) path)
        (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv5 (SP.Below p)))
          (R.localComparison5 p))
      module D = Complete.Complete (λ i → left i ≡ right) bottom
        using (Filler; contractible)
      open D public

    WholeFillers6 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram6 U V → Type ℓ
    WholeFillers6 U V pair = Σ (NormalizedBase6 U V pair) λ base →
      (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p) → NormalizedCell.Filler U V pair base p r u

    wholeContractible6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      isContr (WholeFillers6 U V pair)
    wholeContractible6 U V pair = isContrΣ (normalizedBaseContr6 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → NormalizedCell.contractible U V pair base p r u

    sourceFillers6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) → WholeFillers6 U V pair
    sourceFillers6 U V pair =
      (P.sourceFillers5 U V (lowerPair pair) , refl) ,
      (λ p r u → NormalizedCell.bottom U V pair (P.sourceFillers5 U V (lowerPair pair) , refl) p r u ,
        (λ i → NormalizedCell.bottom U V pair (P.sourceFillers5 U V (lowerPair pair) , refl) p r u))

    interpretFillers6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      WholeFillers6 U V pair → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv6 U)
    interpretFillers6 U V pair fillers = V6.assemble6 (Target.const9 V {X = X}) U
      (P.interpretFillers5 U V (lowerPair pair) (fst (fst fillers)) ,
       (λ p r u → fst (snd fillers p r u)))

    module NormalizeCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V)
      (base : ProgramBase6 U V pair) (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p)
      (cell : ProgramCell.Data U V pair base p r u) where
      module C = ProgramCell U V pair base p r u
        using (path; inclusion; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      pre : NormalizedMap (Target.const9 (K p) {X = X}) (Small.constEnv5 (SP.Below p)) →
        NormalizedMap (Target.const9 V {X = X}) (Small.constEnv5 (SP.Below p))
      pre = strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 C.inclusion {X = X}) (Small.constEnv5 (SP.Below p))
      programLine : I → SP.TotalProgram5 (SP.Below p) V
      programLine i = P.interpretProgramFillers5 (SP.Below p) V (C.path i)
        (C.lowerProgramLine cell i)
      lowerSquare : (i : I) → P.directPair5 (SP.Below p) V (C.path i)
        ≡ Small.makePair5 (SP.Below p) V (programLine i)
      lowerSquare i k = P.interpretFillers5 (SP.Below p) V (C.path i)
        (C.lowerComparisonLine cell i k)
      filler : NormalizedCell.Filler U V pair (normalizeBase6 U V pair base) p r u
      filler = cong (Small.makePair5 (SP.Below p) V) (C.top cell) ,
        Line.Structure.comparison (Target.const9 V {X = X}) (Small.constEnv5 (SP.Below p))
          (λ i → P.directPair5 (SP.Below p) V (C.path i)) programLine
          (Small.makePair5 (SP.Below p) V) lowerSquare
          (cong (SP.mapTotal5 C.inclusion) (Local.localProgram5 p))
          (C.compositionFiller cell)
          (cong pre (R.localComparison5 p)) (λ i k → pre (Local.localTailSquare5 p i k))

    normalizeProgramFillers6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      ProgramFillers6 U V pair → WholeFillers6 U V pair
    normalizeProgramFillers6 U V pair fillers = normalizeBase6 U V pair (fst fillers) ,
      (λ p r u → NormalizeCell.filler U V pair (fst fillers) p r u (snd fillers p r u))

    interpretNormalize6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V)
      (fillers : ProgramFillers6 U V pair) →
      interpretFillers6 U V pair (normalizeProgramFillers6 U V pair fillers)
      ≡ Small.makePair6 U V (interpretProgramFillers6 U V pair fillers)
    interpretNormalize6 U V pair fillers = refl

    directPair6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      NormalizedMap (Target.const9 V {X = X}) (Small.constEnv6 U)
    directPair6 U V pair =
      (λ s → R.refine6 U (Large.makeEnv6 U V pair s)) , R.keep6 U

    interpretSource6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V) →
      interpretFillers6 U V pair (sourceFillers6 U V pair) ≡ directPair6 U V pair
    interpretSource6 U V pair = refl

    directFactorization6 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram6 U V)
      (fillers : ProgramFillers6 U V pair) →
      directPair6 U V pair ≡ Small.makePair6 U V (interpretProgramFillers6 U V pair fillers)
    directFactorization6 U V pair fillers = cong (interpretFillers6 U V pair)
      (isContr→isProp (wholeContractible6 U V pair)
        (sourceFillers6 U V pair) (normalizeProgramFillers6 U V pair fillers))

    restrictNormalizedBase6 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram6 V W) →
      NormalizedBase6 V W pair → NormalizedBase6 U W (LP.restrictTotal6 {U = U} {V = V} {W = W} inclusion pair)
    restrictNormalizedBase6 {U = U} {V = V} {W = W} inclusion pair base =
      P.restrictFillers5 {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) ,
      Cache.Restriction.anyComparison {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) (snd base)

    restrictFillers6 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram6 V W) →
      WholeFillers6 V W pair → WholeFillers6 U W (LP.restrictTotal6 {U = U} {V = V} {W = W} inclusion pair)
    restrictFillers6 {U = U} {V = V} {W = W} inclusion pair fillers = restrictNormalizedBase6 {U = U} {V = V} {W = W} inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate {U = U} {V = V} inclusion u))

    restrictProgramBase6 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram6 V W) →
      ProgramBase6 V W pair → ProgramBase6 U W (LP.restrictTotal6 {U = U} {V = V} {W = W} inclusion pair)
    restrictProgramBase6 {U = U} {V = V} {W = W} inclusion pair base =
      P.restrictProgramFillers5 {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) ,
      Cache.Restriction.comparison {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) (snd base)

    restrictProgramFillers6 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram6 V W) →
      ProgramFillers6 V W pair → ProgramFillers6 U W (LP.restrictTotal6 {U = U} {V = V} {W = W} inclusion pair)
    restrictProgramFillers6 {U = U} {V = V} {W = W} inclusion pair fillers = restrictProgramBase6 {U = U} {V = V} {W = W} inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate {U = U} {V = V} inclusion u))

    normalizeRestriction6 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram6 V W)
      (fillers : ProgramFillers6 V W pair) →
      restrictFillers6 {U = U} {V = V} {W = W} inclusion pair (normalizeProgramFillers6 V W pair fillers)
      ≡ normalizeProgramFillers6 U W (LP.restrictTotal6 {U = U} {V = V} {W = W} inclusion pair)
        (restrictProgramFillers6 {U = U} {V = V} {W = W} inclusion pair fillers)
    normalizeRestriction6 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    preNormalizedBase6 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V) →
      NormalizedBase6 U V pair → NormalizedBase6 U W (LP.mapTotal6 inclusion pair)
    preNormalizedBase6 U V W inclusion pair base =
      P.preFillers5 U V W inclusion (lowerPair pair) (fst base) ,
      Cache.Ambient.anyComparison U V W inclusion (lowerPair pair) (fst base) (snd base)

    preFillers6 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V) →
      WholeFillers6 U V pair → WholeFillers6 U W (LP.mapTotal6 inclusion pair)
    preFillers6 U V W inclusion pair fillers = preNormalizedBase6 U V W inclusion pair (fst fillers) ,
      (λ p r u → cong (pre p) (fst (snd fillers p r u)) ,
        (λ i → cong (pre p) (snd (snd fillers p r u) i)))
      where
      pre : (p : C) → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv5 (SP.Below p)) →
        NormalizedMap (Target.const9 W {X = X}) (Small.constEnv5 (SP.Below p))
      pre p = strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv5 (SP.Below p))

    preProgramBase6 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V) →
      ProgramBase6 U V pair → ProgramBase6 U W (LP.mapTotal6 inclusion pair)
    preProgramBase6 U V W inclusion pair base =
      P.preProgramFillers5 U V W inclusion (lowerPair pair) (fst base) ,
      Cache.Ambient.comparison U V W inclusion (lowerPair pair) (fst base) (snd base)

    module MappedProgramCell (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V)
      (fillers : ProgramFillers6 U V pair)
      (p : C) (r : rank p ≡ 5) (u : SP.Certificate U p) where
      path = LP.cellProgram6 (snd pair) p r u
      cell = snd fillers p r u
      newPair = LP.mapTotal6 {U = U} {V = V} {W = W} inclusion pair
      newBase = preProgramBase6 U V W inclusion pair (fst fillers)
      Family : I → Type ℓ
      Family i = P.ProgramFillers5 (SP.Below p) W
        (LP.mapTotal5 {U = SP.Below p} {V = V} {W = W} inclusion (path i))
      rawLine : (i : I) → Family i
      rawLine i = P.preProgramFillers5 (SP.Below p) V W inclusion (path i) (fst cell i)
      mappedLine : PathP Family
        (ProgramCell.first U W newPair newBase p r u)
        (ProgramCell.last U W newPair newBase p r u)
      mappedLine = PathCast.cast {A = Family}
        {a = rawLine i0} {a' = ProgramCell.first U W newPair newBase p r u}
        {b = rawLine i1} {b' = ProgramCell.last U W newPair newBase p r u}
        (Actions.SourceAmbient.program {U = SP.Below p} {V = U} V W
          (SP.includeFaces u) inclusion (lowerPair pair) (fst (fst fillers)))
        (Actions.Composition.program (SP.Below p) (K p) V W
          (LP.cellInclusion (fst pair) u) inclusion (Local.localLarge5 p)
          (P.ordinaryProgramFillers5 (SP.Below p) (K p) (Local.localLarge5 p)))
        (λ i → rawLine i)

      ComparisonFamily : I → Type ℓ
      ComparisonFamily i =
        P.sourceFillers5 (SP.Below p) W (LP.mapTotal5 {U = SP.Below p} {V = V} {W = W} inclusion (path i))
        ≡ P.normalizeProgramFillers5 (SP.Below p) W
          (LP.mapTotal5 {U = SP.Below p} {V = V} {W = W} inclusion (path i)) (mappedLine i)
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
          (LP.cellInclusion (fst pair) u) inclusion (Local.localLarge5 p)
          (P.ordinaryProgramFillers5 (SP.Below p) (K p) (Local.localLarge5 p))
          (P.comparisonFillers5 (SP.Below p) (K p) (Local.localLarge5 p)))
        (λ i → rawComparison i)

      result : ProgramCell.Data U W newPair newBase p r u
      result = mappedLine , mappedComparison ,
        Composition.mapFiller (SP.mapTotal5 {U = SP.Below p} {V = V} {W = W} inclusion)
          (snd (snd cell))

    preProgramFillers6 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram6 U V) →
      ProgramFillers6 U V pair → ProgramFillers6 U W (LP.mapTotal6 inclusion pair)
    preProgramFillers6 U V W inclusion pair fillers = preProgramBase6 U V W inclusion pair (fst fillers) ,
      (λ p r u → MappedProgramCell.result U V W inclusion pair fillers p r u)

