{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementRetained3 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData3 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData3 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView3 as View
import Hopf.Carriers.Induction.CarrierRefinementExtensionData3 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained2 as Previous
import Hopf.Carriers.Induction.CarrierRefinementCanonicalCell3Filler as LocalPrograms
import Hopf.Carriers.Induction.CarrierRefinementLocalTail2Filler as LocalSquare
import Hopf.Carriers.Induction.CarrierRefinementPathComposition2 as Paths
import Hopf.Foundations.DependentFillerCoherence as Complete
import Hopf.Foundations.DependentRestrictionDataCellFillers as CellData
import Hopf.Foundations.NormalizedKanLineFiller as Line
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
      TotalProgram2; TotalProgram3; mapTotal2; mapTotal3; restrictTotal3; mapCertificate; program3)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (TotalProgram2; TotalProgram3; lowerProgram3; cellProgram3; cellInclusion; mapTotal2; mapTotal3; restrictTotal3)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv2; constEnv3; makePair2; makePair3; restrictEnv2; restrictEnv3)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
    using (makeEnv3)
  module Target = Small.Target using (const9; res9)
  module V3 = View.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (assemble3)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)
  module Local = LocalPrograms.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (localLarge2; localRight2; localProgram2)

  lowerPair : {U : SP.Region} {V : SP.Ambient} → LP.TotalProgram3 U V → LP.TotalProgram2 U V
  lowerPair pair = fst pair , LP.lowerProgram3 (snd pair)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = Prior.Solid solidK
      using (ProgramFillers2; programFillersContr2; ordinaryProgramFillers2;
        preProgramFillers2; interpretProgramFillers2; normalizeProgramFillers2;
        WholeFillers2; wholeContractible2; sourceFillers2; comparisonFillers2;
        preFillers2; interpretFillers2; directPair2;
        restrictFillers2; restrictProgramFillers2)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (localComparison2; refine3; keep3)
    module A = Paths.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (appendLocal2)
    module L = LocalSquare.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (localTailSquare2)

    NormalizedBase3 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram3 U V → Type ℓ
    NormalizedBase3 U V pair = singl (P.sourceFillers2 U V (lowerPair pair))

    normalizedBaseContr3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      isContr (NormalizedBase3 U V pair)
    normalizedBaseContr3 U V pair = isContrSingl (P.sourceFillers2 U V (lowerPair pair))

    ProgramBase3 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram3 U V → Type ℓ
    ProgramBase3 U V pair = Σ (P.ProgramFillers2 U V (lowerPair pair)) λ data₂ →
      P.sourceFillers2 U V (lowerPair pair) ≡ P.normalizeProgramFillers2 U V (lowerPair pair) data₂

    programBaseContr3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      isContr (ProgramBase3 U V pair)
    programBaseContr3 U V pair = isContrΣ (P.programFillersContr2 U V (lowerPair pair)) λ data₂ →
      isContr→isContrPath (P.wholeContractible2 U V (lowerPair pair)) _ _

    normalizeBase3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      ProgramBase3 U V pair → NormalizedBase3 U V pair
    normalizeBase3 U V pair base =
      P.normalizeProgramFillers2 U V (lowerPair pair) (fst base) , snd base

    module ProgramCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V)
      (base : ProgramBase3 U V pair) (p : C) (r : rank p ≡ 2) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram3 (snd pair) p r u
      first = P.restrictProgramFillers2 (SP.includeFaces u) (lowerPair pair) (fst base)
      last = P.preProgramFillers2 (SP.Below p) (K p) V inclusion (Local.localLarge2 p)
        (P.ordinaryProgramFillers2 (SP.Below p) (K p) (Local.localLarge2 p))
      firstComparison = cong (P.restrictFillers2 (SP.includeFaces u) (lowerPair pair)) (snd base)
      lastComparison = cong (P.preFillers2 (SP.Below p) (K p) V inclusion (Local.localLarge2 p))
        (P.comparisonFillers2 (SP.Below p) (K p) (Local.localLarge2 p))
      module D = CellData.Cell
        (λ i → P.ProgramFillers2 (SP.Below p) V (path i))
        (λ i → P.WholeFillers2 (SP.Below p) V (path i))
        (λ i → P.programFillersContr2 (SP.Below p) V (path i))
        (λ i → P.wholeContractible2 (SP.Below p) V (path i))
        (λ i → P.normalizeProgramFillers2 (SP.Below p) V (path i))
        (λ i → P.sourceFillers2 (SP.Below p) V (path i))
        first last firstComparison lastComparison
        (SP.TotalProgram2 (SP.Below p) V)
        (λ i → P.interpretProgramFillers2 (SP.Below p) V (path i))
        (SP.mapTotal2 inclusion (Local.localRight2 p))
        (cong (SP.mapTotal2 inclusion) (Local.localProgram2 p))
        using (Data; contractible; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      open D public

    ProgramFillers3 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram3 U V → Type ℓ
    ProgramFillers3 U V pair = Σ (ProgramBase3 U V pair) λ base →
      (p : C) (r : rank p ≡ 2) (u : SP.Certificate U p) → ProgramCell.Data U V pair base p r u

    programFillersContr3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      isContr (ProgramFillers3 U V pair)
    programFillersContr3 U V pair = isContrΣ (programBaseContr3 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → ProgramCell.contractible U V pair base p r u

    interpretProgramFillers3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      ProgramFillers3 U V pair → SP.TotalProgram3 U V
    interpretProgramFillers3 U V pair data₃ =
      fst lowerProgram , SP.program3 (snd lowerProgram)
        (λ p r u → ProgramCell.top U V pair (fst data₃) p r u (snd data₃ p r u))
      where
      lowerProgram = P.interpretProgramFillers2 U V (lowerPair pair) (fst (fst data₃))

    module NormalizedCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V)
      (base : NormalizedBase3 U V pair) (p : C) (r : rank p ≡ 2) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram3 (snd pair) p r u
      left : I → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv2 (SP.Below p))
      left i = postcomposeNormalized (Target.const9 V {X = X}) (Small.constEnv2 U)
        (Small.restrictEnv2 (SP.includeFaces u))
        (P.interpretFillers2 U V (lowerPair pair) (snd base i))
      right = Small.makePair2 (SP.Below p) V (SP.mapTotal2 inclusion (Local.localRight2 p))
      bottom : left i0 ≡ right
      bottom = A.appendLocal2 p V inclusion path (R.localComparison2 p)
      module D = Complete.Complete (λ i → left i ≡ right) bottom
        using (Filler; contractible)
      open D public

    WholeFillers3 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram3 U V → Type ℓ
    WholeFillers3 U V pair = Σ (NormalizedBase3 U V pair) λ base →
      (p : C) (r : rank p ≡ 2) (u : SP.Certificate U p) → NormalizedCell.Filler U V pair base p r u

    wholeContractible3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      isContr (WholeFillers3 U V pair)
    wholeContractible3 U V pair = isContrΣ (normalizedBaseContr3 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → NormalizedCell.contractible U V pair base p r u

    sourceFillers3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) → WholeFillers3 U V pair
    sourceFillers3 U V pair =
      (P.sourceFillers2 U V (lowerPair pair) , refl) ,
      (λ p r u → NormalizedCell.bottom U V pair (P.sourceFillers2 U V (lowerPair pair) , refl) p r u ,
        (λ i → NormalizedCell.bottom U V pair (P.sourceFillers2 U V (lowerPair pair) , refl) p r u))

    interpretFillers3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      WholeFillers3 U V pair → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv3 U)
    interpretFillers3 U V pair fillers = V3.assemble3 (Target.const9 V {X = X}) U
      (P.interpretFillers2 U V (lowerPair pair) (fst (fst fillers)) ,
       (λ p r u → fst (snd fillers p r u)))

    module NormalizeCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V)
      (base : ProgramBase3 U V pair) (p : C) (r : rank p ≡ 2) (u : SP.Certificate U p)
      (cell : ProgramCell.Data U V pair base p r u) where
      module C = ProgramCell U V pair base p r u
        using (path; inclusion; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      pre : NormalizedMap (Target.const9 (K p) {X = X}) (Small.constEnv2 (SP.Below p)) →
        NormalizedMap (Target.const9 V {X = X}) (Small.constEnv2 (SP.Below p))
      pre = strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 C.inclusion {X = X}) (Small.constEnv2 (SP.Below p))
      programLine : I → SP.TotalProgram2 (SP.Below p) V
      programLine i = P.interpretProgramFillers2 (SP.Below p) V (C.path i)
        (C.lowerProgramLine cell i)
      lowerSquare : (i : I) → P.directPair2 (SP.Below p) V (C.path i)
        ≡ Small.makePair2 (SP.Below p) V (programLine i)
      lowerSquare i k = P.interpretFillers2 (SP.Below p) V (C.path i)
        (C.lowerComparisonLine cell i k)
      filler : NormalizedCell.Filler U V pair (normalizeBase3 U V pair base) p r u
      filler = cong (Small.makePair2 (SP.Below p) V) (C.top cell) ,
        Line.Structure.comparison (Target.const9 V {X = X}) (Small.constEnv2 (SP.Below p))
          (λ i → P.directPair2 (SP.Below p) V (C.path i)) programLine
          (Small.makePair2 (SP.Below p) V) lowerSquare
          (cong (SP.mapTotal2 C.inclusion) (Local.localProgram2 p))
          (C.compositionFiller cell)
          (cong pre (R.localComparison2 p)) (λ i k → pre (L.localTailSquare2 p i k))

    normalizeProgramFillers3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      ProgramFillers3 U V pair → WholeFillers3 U V pair
    normalizeProgramFillers3 U V pair fillers = normalizeBase3 U V pair (fst fillers) ,
      (λ p r u → NormalizeCell.filler U V pair (fst fillers) p r u (snd fillers p r u))

    interpretNormalize3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V)
      (fillers : ProgramFillers3 U V pair) →
      interpretFillers3 U V pair (normalizeProgramFillers3 U V pair fillers)
      ≡ Small.makePair3 U V (interpretProgramFillers3 U V pair fillers)
    interpretNormalize3 U V pair fillers = refl

    directPair3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      NormalizedMap (Target.const9 V {X = X}) (Small.constEnv3 U)
    directPair3 U V pair =
      (λ s → R.refine3 U (Large.makeEnv3 U V pair s)) , R.keep3 U

    interpretSource3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
      interpretFillers3 U V pair (sourceFillers3 U V pair) ≡ directPair3 U V pair
    interpretSource3 U V pair = refl

    directFactorization3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V)
      (fillers : ProgramFillers3 U V pair) →
      directPair3 U V pair ≡ Small.makePair3 U V (interpretProgramFillers3 U V pair fillers)
    directFactorization3 U V pair fillers = cong (interpretFillers3 U V pair)
      (isContr→isProp (wholeContractible3 U V pair)
        (sourceFillers3 U V pair) (normalizeProgramFillers3 U V pair fillers))

    restrictNormalizedBase3 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram3 V W) →
      NormalizedBase3 V W pair → NormalizedBase3 U W (LP.restrictTotal3 inclusion pair)
    restrictNormalizedBase3 inclusion pair base =
      P.restrictFillers2 inclusion (lowerPair pair) (fst base) ,
      cong (P.restrictFillers2 inclusion (lowerPair pair)) (snd base)

    restrictFillers3 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram3 V W) →
      WholeFillers3 V W pair → WholeFillers3 U W (LP.restrictTotal3 inclusion pair)
    restrictFillers3 inclusion pair fillers = restrictNormalizedBase3 inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate inclusion u))

    restrictProgramBase3 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram3 V W) →
      ProgramBase3 V W pair → ProgramBase3 U W (LP.restrictTotal3 inclusion pair)
    restrictProgramBase3 inclusion pair base =
      P.restrictProgramFillers2 inclusion (lowerPair pair) (fst base) ,
      cong (P.restrictFillers2 inclusion (lowerPair pair)) (snd base)

    restrictProgramFillers3 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram3 V W) →
      ProgramFillers3 V W pair → ProgramFillers3 U W (LP.restrictTotal3 inclusion pair)
    restrictProgramFillers3 inclusion pair fillers = restrictProgramBase3 inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate inclusion u))

    normalizeRestriction3 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram3 V W)
      (fillers : ProgramFillers3 V W pair) →
      restrictFillers3 inclusion pair (normalizeProgramFillers3 V W pair fillers)
      ≡ normalizeProgramFillers3 U W (LP.restrictTotal3 inclusion pair)
        (restrictProgramFillers3 inclusion pair fillers)
    normalizeRestriction3 inclusion pair fillers = refl

    preNormalizedBase3 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram3 U V) →
      NormalizedBase3 U V pair → NormalizedBase3 U W (LP.mapTotal3 inclusion pair)
    preNormalizedBase3 U V W inclusion pair base =
      P.preFillers2 U V W inclusion (lowerPair pair) (fst base) ,
      cong (P.preFillers2 U V W inclusion (lowerPair pair)) (snd base)

    preFillers3 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram3 U V) →
      WholeFillers3 U V pair → WholeFillers3 U W (LP.mapTotal3 inclusion pair)
    preFillers3 U V W inclusion pair fillers = preNormalizedBase3 U V W inclusion pair (fst fillers) ,
      (λ p r u → cong (pre p) (fst (snd fillers p r u)) ,
        (λ i → cong (pre p) (snd (snd fillers p r u) i)))
      where
      pre : (p : C) → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv2 (SP.Below p)) →
        NormalizedMap (Target.const9 W {X = X}) (Small.constEnv2 (SP.Below p))
      pre p = strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv2 (SP.Below p))

    preProgramBase3 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram3 U V) →
      ProgramBase3 U V pair → ProgramBase3 U W (LP.mapTotal3 inclusion pair)
    preProgramBase3 U V W inclusion pair base =
      P.preProgramFillers2 U V W inclusion (lowerPair pair) (fst base) ,
      cong (P.preFillers2 U V W inclusion (lowerPair pair)) (snd base)

    preProgramFillers3 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram3 U V) →
      ProgramFillers3 U V pair → ProgramFillers3 U W (LP.mapTotal3 inclusion pair)
    preProgramFillers3 U V W inclusion pair fillers = preProgramBase3 U V W inclusion pair (fst fillers) ,
      (λ p r u →
        (λ i → P.preProgramFillers2 (SP.Below p) V W inclusion
          (LP.cellProgram3 (snd pair) p r u i) (fst (snd fillers p r u) i)) ,
        (λ i k → P.preFillers2 (SP.Below p) V W inclusion
          (LP.cellProgram3 (snd pair) p r u i) (fst (snd (snd fillers p r u)) i k)) ,
        Composition.mapFiller (SP.mapTotal2 inclusion) (snd (snd (snd fillers p r u))))

    normalizeAmbient3 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram3 U V)
      (fillers : ProgramFillers3 U V pair) →
      preFillers3 U V W inclusion pair (normalizeProgramFillers3 U V pair fillers)
      ≡ normalizeProgramFillers3 U W (LP.mapTotal3 inclusion pair)
        (preProgramFillers3 U V W inclusion pair fillers)
    normalizeAmbient3 U V W inclusion pair fillers = refl

    programRestriction3 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram3 V W)
      (fillers : ProgramFillers3 V W pair) →
      SP.restrictTotal3 inclusion (interpretProgramFillers3 V W pair fillers)
      ≡ interpretProgramFillers3 U W (LP.restrictTotal3 inclusion pair)
        (restrictProgramFillers3 inclusion pair fillers)
    programRestriction3 inclusion pair fillers = refl

    programAmbient3 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram3 U V)
      (fillers : ProgramFillers3 U V pair) →
      SP.mapTotal3 inclusion (interpretProgramFillers3 U V pair fillers)
      ≡ interpretProgramFillers3 U W (LP.mapTotal3 inclusion pair)
        (preProgramFillers3 U V W inclusion pair fillers)
    programAmbient3 U V W inclusion pair fillers = refl

    sourceRestriction3 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram3 V W) →
      restrictFillers3 inclusion pair (sourceFillers3 V W pair)
      ≡ sourceFillers3 U W (LP.restrictTotal3 inclusion pair)
    sourceRestriction3 inclusion pair = refl

    sourceAmbient3 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram3 U V) →
      preFillers3 U V W inclusion pair (sourceFillers3 U V pair)
      ≡ sourceFillers3 U W (LP.mapTotal3 inclusion pair)
    sourceAmbient3 U V W inclusion pair = refl

    interpretationRestriction3 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram3 V W)
      (fillers : WholeFillers3 V W pair) →
      postcomposeNormalized (Target.const9 W {X = X}) (Small.constEnv3 V)
        (Small.restrictEnv3 inclusion) (interpretFillers3 V W pair fillers)
      ≡ interpretFillers3 U W (LP.restrictTotal3 inclusion pair) (restrictFillers3 inclusion pair fillers)
    interpretationRestriction3 inclusion pair fillers = refl

    interpretationAmbient3 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram3 U V)
      (fillers : WholeFillers3 U V pair) →
      strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv3 U) (interpretFillers3 U V pair fillers)
      ≡ interpretFillers3 U W (LP.mapTotal3 inclusion pair)
        (preFillers3 U V W inclusion pair fillers)
    interpretationAmbient3 U V W inclusion pair fillers = refl

    abstract
      ordinaryProgramFillers3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
        ProgramFillers3 U V pair
      ordinaryProgramFillers3 U V pair = fst (programFillersContr3 U V pair)

      comparisonFillers3 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram3 U V) →
        sourceFillers3 U V pair ≡ normalizeProgramFillers3 U V pair (ordinaryProgramFillers3 U V pair)
      comparisonFillers3 U V pair = isContr→isProp (wholeContractible3 U V pair)
        (sourceFillers3 U V pair) (normalizeProgramFillers3 U V pair (ordinaryProgramFillers3 U V pair))
