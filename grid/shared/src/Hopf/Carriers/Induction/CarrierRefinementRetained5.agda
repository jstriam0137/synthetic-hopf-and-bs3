{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRefinementRetained5 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData5 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData5 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView5 as View
import Hopf.Carriers.Induction.CarrierRefinementExtensionData5 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained4 as Previous
import Hopf.Carriers.Induction.CarrierRefinementRetainedLocal4 as LocalData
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
      TotalProgram4; TotalProgram5; mapTotal4; mapTotal5; restrictTotal5; mapCertificate; program5)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (TotalProgram4; TotalProgram5; lowerProgram5; cellProgram5; cellInclusion; mapTotal4; mapTotal5; restrictTotal5)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv4; constEnv5; makePair4; makePair5; restrictEnv4; restrictEnv5)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
    using (makeEnv5)
  module Target = Small.Target using (const9; res9)
  module V5 = View.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (assemble5)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)


  lowerPair : {U : SP.Region} {V : SP.Ambient} → LP.TotalProgram5 U V → LP.TotalProgram4 U V
  lowerPair pair = fst pair , LP.lowerProgram5 (snd pair)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = Prior.Solid solidK
      using (ProgramFillers4; programFillersContr4; ordinaryProgramFillers4;
        preProgramFillers4; interpretProgramFillers4; normalizeProgramFillers4;
        WholeFillers4; wholeContractible4; sourceFillers4; comparisonFillers4;
        preFillers4; interpretFillers4; directPair4;
        restrictFillers4; restrictProgramFillers4)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (localComparison4; refine5; keep5)
    module Local = LocalData.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localLarge4; localRight4; localProgram4; localTailSquare4)

    NormalizedBase5 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram5 U V → Type ℓ
    NormalizedBase5 U V pair = singl (P.sourceFillers4 U V (lowerPair pair))

    normalizedBaseContr5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      isContr (NormalizedBase5 U V pair)
    normalizedBaseContr5 U V pair = isContrSingl {A = P.WholeFillers4 U V (lowerPair pair)} (P.sourceFillers4 U V (lowerPair pair))

    ProgramBase5 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram5 U V → Type ℓ
    ProgramBase5 U V pair = Σ (P.ProgramFillers4 U V (lowerPair pair)) λ data₂ →
      P.sourceFillers4 U V (lowerPair pair) ≡ P.normalizeProgramFillers4 U V (lowerPair pair) data₂

    programBaseContr5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      isContr (ProgramBase5 U V pair)
    programBaseContr5 U V pair = isContrΣ (P.programFillersContr4 U V (lowerPair pair)) λ data₂ →
      isContr→isContrPath (P.wholeContractible4 U V (lowerPair pair)) _ _

    normalizeBase5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      ProgramBase5 U V pair → NormalizedBase5 U V pair
    normalizeBase5 U V pair base =
      P.normalizeProgramFillers4 U V (lowerPair pair) (fst base) , snd base

    module ProgramCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V)
      (base : ProgramBase5 U V pair) (p : C) (r : rank p ≡ 4) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram5 (snd pair) p r u
      first = P.restrictProgramFillers4 (SP.includeFaces u) (lowerPair pair) (fst base)
      last = P.preProgramFillers4 (SP.Below p) (K p) V inclusion (Local.localLarge4 p)
        (P.ordinaryProgramFillers4 (SP.Below p) (K p) (Local.localLarge4 p))
      firstComparison = cong (P.restrictFillers4 (SP.includeFaces u) (lowerPair pair)) (snd base)
      lastComparison = cong (P.preFillers4 (SP.Below p) (K p) V inclusion (Local.localLarge4 p))
        (P.comparisonFillers4 (SP.Below p) (K p) (Local.localLarge4 p))
      module D = CellData.Cell
        (λ i → P.ProgramFillers4 (SP.Below p) V (path i))
        (λ i → P.WholeFillers4 (SP.Below p) V (path i))
        (λ i → P.programFillersContr4 (SP.Below p) V (path i))
        (λ i → P.wholeContractible4 (SP.Below p) V (path i))
        (λ i → P.normalizeProgramFillers4 (SP.Below p) V (path i))
        (λ i → P.sourceFillers4 (SP.Below p) V (path i))
        first last firstComparison lastComparison
        (SP.TotalProgram4 (SP.Below p) V)
        (λ i → P.interpretProgramFillers4 (SP.Below p) V (path i))
        (SP.mapTotal4 inclusion (Local.localRight4 p))
        (cong (SP.mapTotal4 inclusion) (Local.localProgram4 p))
        using (Data; contractible; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      open D public

    ProgramFillers5 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram5 U V → Type ℓ
    ProgramFillers5 U V pair = Σ (ProgramBase5 U V pair) λ base →
      (p : C) (r : rank p ≡ 4) (u : SP.Certificate U p) → ProgramCell.Data U V pair base p r u

    programFillersContr5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      isContr (ProgramFillers5 U V pair)
    programFillersContr5 U V pair = isContrΣ (programBaseContr5 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → ProgramCell.contractible U V pair base p r u

    interpretProgramFillers5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      ProgramFillers5 U V pair → SP.TotalProgram5 U V
    interpretProgramFillers5 U V pair data₃ =
      fst lowerProgram , SP.program5 (snd lowerProgram)
        (λ p r u → ProgramCell.top U V pair (fst data₃) p r u (snd data₃ p r u))
      where
      lowerProgram = P.interpretProgramFillers4 U V (lowerPair pair) (fst (fst data₃))

    module NormalizedCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V)
      (base : NormalizedBase5 U V pair) (p : C) (r : rank p ≡ 4) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram5 (snd pair) p r u
      left : I → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv4 (SP.Below p))
      left i = postcomposeNormalized (Target.const9 V {X = X}) (Small.constEnv4 U)
        (Small.restrictEnv4 (SP.includeFaces u))
        (P.interpretFillers4 U V (lowerPair pair) (snd base i))
      right = Small.makePair4 (SP.Below p) V (SP.mapTotal4 inclusion (Local.localRight4 p))
      bottom : left i0 ≡ right
      bottom = Kan.Structure.concatenate (Target.const9 V {X = X}) (Small.constEnv4 (SP.Below p))
        (cong (P.directPair4 (SP.Below p) V) path)
        (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv4 (SP.Below p)))
          (R.localComparison4 p))
      module D = Complete.Complete (λ i → left i ≡ right) bottom
        using (Filler; contractible)
      open D public

    WholeFillers5 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram5 U V → Type ℓ
    WholeFillers5 U V pair = Σ (NormalizedBase5 U V pair) λ base →
      (p : C) (r : rank p ≡ 4) (u : SP.Certificate U p) → NormalizedCell.Filler U V pair base p r u

    wholeContractible5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      isContr (WholeFillers5 U V pair)
    wholeContractible5 U V pair = isContrΣ (normalizedBaseContr5 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → NormalizedCell.contractible U V pair base p r u

    sourceFillers5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) → WholeFillers5 U V pair
    sourceFillers5 U V pair =
      (P.sourceFillers4 U V (lowerPair pair) , refl) ,
      (λ p r u → NormalizedCell.bottom U V pair (P.sourceFillers4 U V (lowerPair pair) , refl) p r u ,
        (λ i → NormalizedCell.bottom U V pair (P.sourceFillers4 U V (lowerPair pair) , refl) p r u))

    interpretFillers5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      WholeFillers5 U V pair → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv5 U)
    interpretFillers5 U V pair fillers = V5.assemble5 (Target.const9 V {X = X}) U
      (P.interpretFillers4 U V (lowerPair pair) (fst (fst fillers)) ,
       (λ p r u → fst (snd fillers p r u)))

    module NormalizeCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V)
      (base : ProgramBase5 U V pair) (p : C) (r : rank p ≡ 4) (u : SP.Certificate U p)
      (cell : ProgramCell.Data U V pair base p r u) where
      module C = ProgramCell U V pair base p r u
        using (path; inclusion; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      pre : NormalizedMap (Target.const9 (K p) {X = X}) (Small.constEnv4 (SP.Below p)) →
        NormalizedMap (Target.const9 V {X = X}) (Small.constEnv4 (SP.Below p))
      pre = strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 C.inclusion {X = X}) (Small.constEnv4 (SP.Below p))
      programLine : I → SP.TotalProgram4 (SP.Below p) V
      programLine i = P.interpretProgramFillers4 (SP.Below p) V (C.path i)
        (C.lowerProgramLine cell i)
      lowerSquare : (i : I) → P.directPair4 (SP.Below p) V (C.path i)
        ≡ Small.makePair4 (SP.Below p) V (programLine i)
      lowerSquare i k = P.interpretFillers4 (SP.Below p) V (C.path i)
        (C.lowerComparisonLine cell i k)
      filler : NormalizedCell.Filler U V pair (normalizeBase5 U V pair base) p r u
      filler = cong (Small.makePair4 (SP.Below p) V) (C.top cell) ,
        Line.Structure.comparison (Target.const9 V {X = X}) (Small.constEnv4 (SP.Below p))
          (λ i → P.directPair4 (SP.Below p) V (C.path i)) programLine
          (Small.makePair4 (SP.Below p) V) lowerSquare
          (cong (SP.mapTotal4 C.inclusion) (Local.localProgram4 p))
          (C.compositionFiller cell)
          (cong pre (R.localComparison4 p)) (λ i k → pre (Local.localTailSquare4 p i k))

    normalizeProgramFillers5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      ProgramFillers5 U V pair → WholeFillers5 U V pair
    normalizeProgramFillers5 U V pair fillers = normalizeBase5 U V pair (fst fillers) ,
      (λ p r u → NormalizeCell.filler U V pair (fst fillers) p r u (snd fillers p r u))

    interpretNormalize5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V)
      (fillers : ProgramFillers5 U V pair) →
      interpretFillers5 U V pair (normalizeProgramFillers5 U V pair fillers)
      ≡ Small.makePair5 U V (interpretProgramFillers5 U V pair fillers)
    interpretNormalize5 U V pair fillers = refl

    directPair5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      NormalizedMap (Target.const9 V {X = X}) (Small.constEnv5 U)
    directPair5 U V pair =
      (λ s → R.refine5 U (Large.makeEnv5 U V pair s)) , R.keep5 U

    interpretSource5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
      interpretFillers5 U V pair (sourceFillers5 U V pair) ≡ directPair5 U V pair
    interpretSource5 U V pair = refl

    directFactorization5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V)
      (fillers : ProgramFillers5 U V pair) →
      directPair5 U V pair ≡ Small.makePair5 U V (interpretProgramFillers5 U V pair fillers)
    directFactorization5 U V pair fillers = cong (interpretFillers5 U V pair)
      (isContr→isProp (wholeContractible5 U V pair)
        (sourceFillers5 U V pair) (normalizeProgramFillers5 U V pair fillers))

    restrictNormalizedBase5 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram5 V W) →
      NormalizedBase5 V W pair → NormalizedBase5 U W (LP.restrictTotal5 {U = U} {V = V} {W = W} inclusion pair)
    restrictNormalizedBase5 {U = U} {V = V} {W = W} inclusion pair base =
      P.restrictFillers4 {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) ,
      cong (P.restrictFillers4 {U = U} {V = V} {W = W} inclusion (lowerPair pair)) (snd base)

    restrictFillers5 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram5 V W) →
      WholeFillers5 V W pair → WholeFillers5 U W (LP.restrictTotal5 {U = U} {V = V} {W = W} inclusion pair)
    restrictFillers5 {U = U} {V = V} {W = W} inclusion pair fillers = restrictNormalizedBase5 {U = U} {V = V} {W = W} inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate {U = U} {V = V} inclusion u))

    restrictProgramBase5 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram5 V W) →
      ProgramBase5 V W pair → ProgramBase5 U W (LP.restrictTotal5 {U = U} {V = V} {W = W} inclusion pair)
    restrictProgramBase5 {U = U} {V = V} {W = W} inclusion pair base =
      P.restrictProgramFillers4 {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) ,
      cong (P.restrictFillers4 {U = U} {V = V} {W = W} inclusion (lowerPair pair)) (snd base)

    restrictProgramFillers5 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram5 V W) →
      ProgramFillers5 V W pair → ProgramFillers5 U W (LP.restrictTotal5 {U = U} {V = V} {W = W} inclusion pair)
    restrictProgramFillers5 {U = U} {V = V} {W = W} inclusion pair fillers = restrictProgramBase5 {U = U} {V = V} {W = W} inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate {U = U} {V = V} inclusion u))

    normalizeRestriction5 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram5 V W)
      (fillers : ProgramFillers5 V W pair) →
      restrictFillers5 {U = U} {V = V} {W = W} inclusion pair (normalizeProgramFillers5 V W pair fillers)
      ≡ normalizeProgramFillers5 U W (LP.restrictTotal5 {U = U} {V = V} {W = W} inclusion pair)
        (restrictProgramFillers5 {U = U} {V = V} {W = W} inclusion pair fillers)
    normalizeRestriction5 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    preNormalizedBase5 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram5 U V) →
      NormalizedBase5 U V pair → NormalizedBase5 U W (LP.mapTotal5 inclusion pair)
    preNormalizedBase5 U V W inclusion pair base =
      P.preFillers4 U V W inclusion (lowerPair pair) (fst base) ,
      cong (P.preFillers4 U V W inclusion (lowerPair pair)) (snd base)

    preFillers5 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram5 U V) →
      WholeFillers5 U V pair → WholeFillers5 U W (LP.mapTotal5 inclusion pair)
    preFillers5 U V W inclusion pair fillers = preNormalizedBase5 U V W inclusion pair (fst fillers) ,
      (λ p r u → cong (pre p) (fst (snd fillers p r u)) ,
        (λ i → cong (pre p) (snd (snd fillers p r u) i)))
      where
      pre : (p : C) → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv4 (SP.Below p)) →
        NormalizedMap (Target.const9 W {X = X}) (Small.constEnv4 (SP.Below p))
      pre p = strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv4 (SP.Below p))

    preProgramBase5 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram5 U V) →
      ProgramBase5 U V pair → ProgramBase5 U W (LP.mapTotal5 inclusion pair)
    preProgramBase5 U V W inclusion pair base =
      P.preProgramFillers4 U V W inclusion (lowerPair pair) (fst base) ,
      cong (P.preFillers4 U V W inclusion (lowerPair pair)) (snd base)

    preProgramFillers5 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram5 U V) →
      ProgramFillers5 U V pair → ProgramFillers5 U W (LP.mapTotal5 inclusion pair)
    preProgramFillers5 U V W inclusion pair fillers = preProgramBase5 U V W inclusion pair (fst fillers) ,
      (λ p r u →
        (λ i → P.preProgramFillers4 (SP.Below p) V W inclusion
          (LP.cellProgram5 (snd pair) p r u i) (fst (snd fillers p r u) i)) ,
        (λ i k → P.preFillers4 (SP.Below p) V W inclusion
          (LP.cellProgram5 (snd pair) p r u i) (fst (snd (snd fillers p r u)) i k)) ,
        Composition.mapFiller (SP.mapTotal4 inclusion) (snd (snd (snd fillers p r u))))

    normalizeAmbient5 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram5 U V)
      (fillers : ProgramFillers5 U V pair) →
      preFillers5 U V W inclusion pair (normalizeProgramFillers5 U V pair fillers)
      ≡ normalizeProgramFillers5 U W (LP.mapTotal5 inclusion pair)
        (preProgramFillers5 U V W inclusion pair fillers)
    normalizeAmbient5 U V W inclusion pair fillers = refl

    programRestriction5 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram5 V W)
      (fillers : ProgramFillers5 V W pair) →
      SP.restrictTotal5 {U = U} {V = V} {W = W} inclusion (interpretProgramFillers5 V W pair fillers)
      ≡ interpretProgramFillers5 U W (LP.restrictTotal5 {U = U} {V = V} {W = W} inclusion pair)
        (restrictProgramFillers5 {U = U} {V = V} {W = W} inclusion pair fillers)
    programRestriction5 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    programAmbient5 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram5 U V)
      (fillers : ProgramFillers5 U V pair) →
      SP.mapTotal5 inclusion (interpretProgramFillers5 U V pair fillers)
      ≡ interpretProgramFillers5 U W (LP.mapTotal5 inclusion pair)
        (preProgramFillers5 U V W inclusion pair fillers)
    programAmbient5 U V W inclusion pair fillers = refl

    sourceRestriction5 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram5 V W) →
      restrictFillers5 {U = U} {V = V} {W = W} inclusion pair (sourceFillers5 V W pair)
      ≡ sourceFillers5 U W (LP.restrictTotal5 {U = U} {V = V} {W = W} inclusion pair)
    sourceRestriction5 {U = U} {V = V} {W = W} inclusion pair = refl

    sourceAmbient5 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram5 U V) →
      preFillers5 U V W inclusion pair (sourceFillers5 U V pair)
      ≡ sourceFillers5 U W (LP.mapTotal5 inclusion pair)
    sourceAmbient5 U V W inclusion pair = refl

    interpretationRestriction5 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram5 V W)
      (fillers : WholeFillers5 V W pair) →
      postcomposeNormalized (Target.const9 W {X = X}) (Small.constEnv5 V)
        (Small.restrictEnv5 {U = U} {V = V} inclusion) (interpretFillers5 V W pair fillers)
      ≡ interpretFillers5 U W (LP.restrictTotal5 {U = U} {V = V} {W = W} inclusion pair) (restrictFillers5 {U = U} {V = V} {W = W} inclusion pair fillers)
    interpretationRestriction5 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    interpretationAmbient5 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram5 U V)
      (fillers : WholeFillers5 U V pair) →
      strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv5 U) (interpretFillers5 U V pair fillers)
      ≡ interpretFillers5 U W (LP.mapTotal5 inclusion pair)
        (preFillers5 U V W inclusion pair fillers)
    interpretationAmbient5 U V W inclusion pair fillers = refl

    abstract
      ordinaryProgramFillers5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
        ProgramFillers5 U V pair
      ordinaryProgramFillers5 U V pair = fst (programFillersContr5 U V pair)

      comparisonFillers5 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram5 U V) →
        sourceFillers5 U V pair ≡ normalizeProgramFillers5 U V pair (ordinaryProgramFillers5 U V pair)
      comparisonFillers5 U V pair = isContr→isProp (wholeContractible5 U V pair)
        (sourceFillers5 U V pair) (normalizeProgramFillers5 U V pair (ordinaryProgramFillers5 U V pair))
