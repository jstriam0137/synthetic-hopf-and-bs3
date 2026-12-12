{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierRefinementRetained4 where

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
import Hopf.Carriers.Induction.CarrierRestrictionData4 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData4 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView4 as View
import Hopf.Carriers.Induction.CarrierRefinementExtensionData4 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementRetained3 as Previous
import Hopf.Carriers.Induction.CarrierRefinementRetainedLocal3 as LocalData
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
      TotalProgram3; TotalProgram4; mapTotal3; mapTotal4; restrictTotal4; mapCertificate; program4)
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
    using (TotalProgram3; TotalProgram4; lowerProgram4; cellProgram4; cellInclusion; mapTotal3; mapTotal4; restrictTotal4)
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (module Target; constEnv3; constEnv4; makePair3; makePair4; restrictEnv3; restrictEnv4)
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
    using (makeEnv4)
  module Target = Small.Target using (const9; res9)
  module V4 = View.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
    using (assemble4)
  module Prior = Previous.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X using (module Solid)


  lowerPair : {U : SP.Region} {V : SP.Ambient} → LP.TotalProgram4 U V → LP.TotalProgram3 U V
  lowerPair pair = fst pair , LP.lowerProgram4 (snd pair)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module P = Prior.Solid solidK
      using (ProgramFillers3; programFillersContr3; ordinaryProgramFillers3;
        preProgramFillers3; interpretProgramFillers3; normalizeProgramFillers3;
        WholeFillers3; wholeContractible3; sourceFillers3; comparisonFillers3;
        preFillers3; interpretFillers3; directPair3;
        restrictFillers3; restrictProgramFillers3)
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK using (localComparison3; refine4; keep4)
    module Local = LocalData.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
      using (localLarge3; localRight3; localProgram3; localTailSquare3)

    NormalizedBase4 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram4 U V → Type ℓ
    NormalizedBase4 U V pair = singl (P.sourceFillers3 U V (lowerPair pair))

    normalizedBaseContr4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      isContr (NormalizedBase4 U V pair)
    normalizedBaseContr4 U V pair = isContrSingl {A = P.WholeFillers3 U V (lowerPair pair)} (P.sourceFillers3 U V (lowerPair pair))

    ProgramBase4 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram4 U V → Type ℓ
    ProgramBase4 U V pair = Σ (P.ProgramFillers3 U V (lowerPair pair)) λ data₂ →
      P.sourceFillers3 U V (lowerPair pair) ≡ P.normalizeProgramFillers3 U V (lowerPair pair) data₂

    programBaseContr4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      isContr (ProgramBase4 U V pair)
    programBaseContr4 U V pair = isContrΣ (P.programFillersContr3 U V (lowerPair pair)) λ data₂ →
      isContr→isContrPath (P.wholeContractible3 U V (lowerPair pair)) _ _

    normalizeBase4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      ProgramBase4 U V pair → NormalizedBase4 U V pair
    normalizeBase4 U V pair base =
      P.normalizeProgramFillers3 U V (lowerPair pair) (fst base) , snd base

    module ProgramCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V)
      (base : ProgramBase4 U V pair) (p : C) (r : rank p ≡ 3) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram4 (snd pair) p r u
      first = P.restrictProgramFillers3 (SP.includeFaces u) (lowerPair pair) (fst base)
      last = P.preProgramFillers3 (SP.Below p) (K p) V inclusion (Local.localLarge3 p)
        (P.ordinaryProgramFillers3 (SP.Below p) (K p) (Local.localLarge3 p))
      firstComparison = cong (P.restrictFillers3 (SP.includeFaces u) (lowerPair pair)) (snd base)
      lastComparison = cong (P.preFillers3 (SP.Below p) (K p) V inclusion (Local.localLarge3 p))
        (P.comparisonFillers3 (SP.Below p) (K p) (Local.localLarge3 p))
      module D = CellData.Cell
        (λ i → P.ProgramFillers3 (SP.Below p) V (path i))
        (λ i → P.WholeFillers3 (SP.Below p) V (path i))
        (λ i → P.programFillersContr3 (SP.Below p) V (path i))
        (λ i → P.wholeContractible3 (SP.Below p) V (path i))
        (λ i → P.normalizeProgramFillers3 (SP.Below p) V (path i))
        (λ i → P.sourceFillers3 (SP.Below p) V (path i))
        first last firstComparison lastComparison
        (SP.TotalProgram3 (SP.Below p) V)
        (λ i → P.interpretProgramFillers3 (SP.Below p) V (path i))
        (SP.mapTotal3 inclusion (Local.localRight3 p))
        (cong (SP.mapTotal3 inclusion) (Local.localProgram3 p))
        using (Data; contractible; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      open D public

    ProgramFillers4 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram4 U V → Type ℓ
    ProgramFillers4 U V pair = Σ (ProgramBase4 U V pair) λ base →
      (p : C) (r : rank p ≡ 3) (u : SP.Certificate U p) → ProgramCell.Data U V pair base p r u

    programFillersContr4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      isContr (ProgramFillers4 U V pair)
    programFillersContr4 U V pair = isContrΣ (programBaseContr4 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → ProgramCell.contractible U V pair base p r u

    interpretProgramFillers4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      ProgramFillers4 U V pair → SP.TotalProgram4 U V
    interpretProgramFillers4 U V pair data₃ =
      fst lowerProgram , SP.program4 (snd lowerProgram)
        (λ p r u → ProgramCell.top U V pair (fst data₃) p r u (snd data₃ p r u))
      where
      lowerProgram = P.interpretProgramFillers3 U V (lowerPair pair) (fst (fst data₃))

    module NormalizedCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V)
      (base : NormalizedBase4 U V pair) (p : C) (r : rank p ≡ 3) (u : SP.Certificate U p) where
      inclusion = LP.cellInclusion (fst pair) u
      path = LP.cellProgram4 (snd pair) p r u
      left : I → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv3 (SP.Below p))
      left i = postcomposeNormalized (Target.const9 V {X = X}) (Small.constEnv3 U)
        (Small.restrictEnv3 (SP.includeFaces u))
        (P.interpretFillers3 U V (lowerPair pair) (snd base i))
      right = Small.makePair3 (SP.Below p) V (SP.mapTotal3 inclusion (Local.localRight3 p))
      bottom : left i0 ≡ right
      bottom = Kan.Structure.concatenate (Target.const9 V {X = X}) (Small.constEnv3 (SP.Below p))
        (cong (P.directPair3 (SP.Below p) V) path)
        (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv3 (SP.Below p)))
          (R.localComparison3 p))
      module D = Complete.Complete (λ i → left i ≡ right) bottom
        using (Filler; contractible)
      open D public

    WholeFillers4 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram4 U V → Type ℓ
    WholeFillers4 U V pair = Σ (NormalizedBase4 U V pair) λ base →
      (p : C) (r : rank p ≡ 3) (u : SP.Certificate U p) → NormalizedCell.Filler U V pair base p r u

    wholeContractible4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      isContr (WholeFillers4 U V pair)
    wholeContractible4 U V pair = isContrΣ (normalizedBaseContr4 U V pair) λ base →
      isContrΠ λ p → isContrΠ λ r → isContrΠ λ u → NormalizedCell.contractible U V pair base p r u

    sourceFillers4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) → WholeFillers4 U V pair
    sourceFillers4 U V pair =
      (P.sourceFillers3 U V (lowerPair pair) , refl) ,
      (λ p r u → NormalizedCell.bottom U V pair (P.sourceFillers3 U V (lowerPair pair) , refl) p r u ,
        (λ i → NormalizedCell.bottom U V pair (P.sourceFillers3 U V (lowerPair pair) , refl) p r u))

    interpretFillers4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      WholeFillers4 U V pair → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv4 U)
    interpretFillers4 U V pair fillers = V4.assemble4 (Target.const9 V {X = X}) U
      (P.interpretFillers3 U V (lowerPair pair) (fst (fst fillers)) ,
       (λ p r u → fst (snd fillers p r u)))

    module NormalizeCell (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V)
      (base : ProgramBase4 U V pair) (p : C) (r : rank p ≡ 3) (u : SP.Certificate U p)
      (cell : ProgramCell.Data U V pair base p r u) where
      module C = ProgramCell U V pair base p r u
        using (path; inclusion; lowerProgramLine; lowerComparisonLine; compositionFiller; top)
      pre : NormalizedMap (Target.const9 (K p) {X = X}) (Small.constEnv3 (SP.Below p)) →
        NormalizedMap (Target.const9 V {X = X}) (Small.constEnv3 (SP.Below p))
      pre = strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 C.inclusion {X = X}) (Small.constEnv3 (SP.Below p))
      programLine : I → SP.TotalProgram3 (SP.Below p) V
      programLine i = P.interpretProgramFillers3 (SP.Below p) V (C.path i)
        (C.lowerProgramLine cell i)
      lowerSquare : (i : I) → P.directPair3 (SP.Below p) V (C.path i)
        ≡ Small.makePair3 (SP.Below p) V (programLine i)
      lowerSquare i k = P.interpretFillers3 (SP.Below p) V (C.path i)
        (C.lowerComparisonLine cell i k)
      filler : NormalizedCell.Filler U V pair (normalizeBase4 U V pair base) p r u
      filler = cong (Small.makePair3 (SP.Below p) V) (C.top cell) ,
        Line.Structure.comparison (Target.const9 V {X = X}) (Small.constEnv3 (SP.Below p))
          (λ i → P.directPair3 (SP.Below p) V (C.path i)) programLine
          (Small.makePair3 (SP.Below p) V) lowerSquare
          (cong (SP.mapTotal3 C.inclusion) (Local.localProgram3 p))
          (C.compositionFiller cell)
          (cong pre (R.localComparison3 p)) (λ i k → pre (Local.localTailSquare3 p i k))

    normalizeProgramFillers4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      ProgramFillers4 U V pair → WholeFillers4 U V pair
    normalizeProgramFillers4 U V pair fillers = normalizeBase4 U V pair (fst fillers) ,
      (λ p r u → NormalizeCell.filler U V pair (fst fillers) p r u (snd fillers p r u))

    interpretNormalize4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V)
      (fillers : ProgramFillers4 U V pair) →
      interpretFillers4 U V pair (normalizeProgramFillers4 U V pair fillers)
      ≡ Small.makePair4 U V (interpretProgramFillers4 U V pair fillers)
    interpretNormalize4 U V pair fillers = refl

    directPair4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      NormalizedMap (Target.const9 V {X = X}) (Small.constEnv4 U)
    directPair4 U V pair =
      (λ s → R.refine4 U (Large.makeEnv4 U V pair s)) , R.keep4 U

    interpretSource4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
      interpretFillers4 U V pair (sourceFillers4 U V pair) ≡ directPair4 U V pair
    interpretSource4 U V pair = refl

    directFactorization4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V)
      (fillers : ProgramFillers4 U V pair) →
      directPair4 U V pair ≡ Small.makePair4 U V (interpretProgramFillers4 U V pair fillers)
    directFactorization4 U V pair fillers = cong (interpretFillers4 U V pair)
      (isContr→isProp (wholeContractible4 U V pair)
        (sourceFillers4 U V pair) (normalizeProgramFillers4 U V pair fillers))

    restrictNormalizedBase4 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram4 V W) →
      NormalizedBase4 V W pair → NormalizedBase4 U W (LP.restrictTotal4 {U = U} {V = V} {W = W} inclusion pair)
    restrictNormalizedBase4 {U = U} {V = V} {W = W} inclusion pair base =
      P.restrictFillers3 {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) ,
      cong (P.restrictFillers3 {U = U} {V = V} {W = W} inclusion (lowerPair pair)) (snd base)

    restrictFillers4 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram4 V W) →
      WholeFillers4 V W pair → WholeFillers4 U W (LP.restrictTotal4 {U = U} {V = V} {W = W} inclusion pair)
    restrictFillers4 {U = U} {V = V} {W = W} inclusion pair fillers = restrictNormalizedBase4 {U = U} {V = V} {W = W} inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate {U = U} {V = V} inclusion u))

    restrictProgramBase4 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram4 V W) →
      ProgramBase4 V W pair → ProgramBase4 U W (LP.restrictTotal4 {U = U} {V = V} {W = W} inclusion pair)
    restrictProgramBase4 {U = U} {V = V} {W = W} inclusion pair base =
      P.restrictProgramFillers3 {U = U} {V = V} {W = W} inclusion (lowerPair pair) (fst base) ,
      cong (P.restrictFillers3 {U = U} {V = V} {W = W} inclusion (lowerPair pair)) (snd base)

    restrictProgramFillers4 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram4 V W) →
      ProgramFillers4 V W pair → ProgramFillers4 U W (LP.restrictTotal4 {U = U} {V = V} {W = W} inclusion pair)
    restrictProgramFillers4 {U = U} {V = V} {W = W} inclusion pair fillers = restrictProgramBase4 {U = U} {V = V} {W = W} inclusion pair (fst fillers) ,
      (λ p r u → snd fillers p r (SP.mapCertificate {U = U} {V = V} inclusion u))

    normalizeRestriction4 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram4 V W)
      (fillers : ProgramFillers4 V W pair) →
      restrictFillers4 {U = U} {V = V} {W = W} inclusion pair (normalizeProgramFillers4 V W pair fillers)
      ≡ normalizeProgramFillers4 U W (LP.restrictTotal4 {U = U} {V = V} {W = W} inclusion pair)
        (restrictProgramFillers4 {U = U} {V = V} {W = W} inclusion pair fillers)
    normalizeRestriction4 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    preNormalizedBase4 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram4 U V) →
      NormalizedBase4 U V pair → NormalizedBase4 U W (LP.mapTotal4 inclusion pair)
    preNormalizedBase4 U V W inclusion pair base =
      P.preFillers3 U V W inclusion (lowerPair pair) (fst base) ,
      cong (P.preFillers3 U V W inclusion (lowerPair pair)) (snd base)

    preFillers4 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram4 U V) →
      WholeFillers4 U V pair → WholeFillers4 U W (LP.mapTotal4 inclusion pair)
    preFillers4 U V W inclusion pair fillers = preNormalizedBase4 U V W inclusion pair (fst fillers) ,
      (λ p r u → cong (pre p) (fst (snd fillers p r u)) ,
        (λ i → cong (pre p) (snd (snd fillers p r u) i)))
      where
      pre : (p : C) → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv3 (SP.Below p)) →
        NormalizedMap (Target.const9 W {X = X}) (Small.constEnv3 (SP.Below p))
      pre p = strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv3 (SP.Below p))

    preProgramBase4 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram4 U V) →
      ProgramBase4 U V pair → ProgramBase4 U W (LP.mapTotal4 inclusion pair)
    preProgramBase4 U V W inclusion pair base =
      P.preProgramFillers3 U V W inclusion (lowerPair pair) (fst base) ,
      cong (P.preFillers3 U V W inclusion (lowerPair pair)) (snd base)

    preProgramFillers4 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram4 U V) →
      ProgramFillers4 U V pair → ProgramFillers4 U W (LP.mapTotal4 inclusion pair)
    preProgramFillers4 U V W inclusion pair fillers = preProgramBase4 U V W inclusion pair (fst fillers) ,
      (λ p r u →
        (λ i → P.preProgramFillers3 (SP.Below p) V W inclusion
          (LP.cellProgram4 (snd pair) p r u i) (fst (snd fillers p r u) i)) ,
        (λ i k → P.preFillers3 (SP.Below p) V W inclusion
          (LP.cellProgram4 (snd pair) p r u i) (fst (snd (snd fillers p r u)) i k)) ,
        Composition.mapFiller (SP.mapTotal3 inclusion) (snd (snd (snd fillers p r u))))

    normalizeAmbient4 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram4 U V)
      (fillers : ProgramFillers4 U V pair) →
      preFillers4 U V W inclusion pair (normalizeProgramFillers4 U V pair fillers)
      ≡ normalizeProgramFillers4 U W (LP.mapTotal4 inclusion pair)
        (preProgramFillers4 U V W inclusion pair fillers)
    normalizeAmbient4 U V W inclusion pair fillers = refl

    programRestriction4 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram4 V W)
      (fillers : ProgramFillers4 V W pair) →
      SP.restrictTotal4 {U = U} {V = V} {W = W} inclusion (interpretProgramFillers4 V W pair fillers)
      ≡ interpretProgramFillers4 U W (LP.restrictTotal4 {U = U} {V = V} {W = W} inclusion pair)
        (restrictProgramFillers4 {U = U} {V = V} {W = W} inclusion pair fillers)
    programRestriction4 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    programAmbient4 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram4 U V)
      (fillers : ProgramFillers4 U V pair) →
      SP.mapTotal4 inclusion (interpretProgramFillers4 U V pair fillers)
      ≡ interpretProgramFillers4 U W (LP.mapTotal4 inclusion pair)
        (preProgramFillers4 U V W inclusion pair fillers)
    programAmbient4 U V W inclusion pair fillers = refl

    sourceRestriction4 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram4 V W) →
      restrictFillers4 {U = U} {V = V} {W = W} inclusion pair (sourceFillers4 V W pair)
      ≡ sourceFillers4 U W (LP.restrictTotal4 {U = U} {V = V} {W = W} inclusion pair)
    sourceRestriction4 {U = U} {V = V} {W = W} inclusion pair = refl

    sourceAmbient4 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram4 U V) →
      preFillers4 U V W inclusion pair (sourceFillers4 U V pair)
      ≡ sourceFillers4 U W (LP.mapTotal4 inclusion pair)
    sourceAmbient4 U V W inclusion pair = refl

    interpretationRestriction4 : {U V : SP.Region} {W : SP.Ambient}
      (inclusion : SP.Include U V) (pair : LP.TotalProgram4 V W)
      (fillers : WholeFillers4 V W pair) →
      postcomposeNormalized (Target.const9 W {X = X}) (Small.constEnv4 V)
        (Small.restrictEnv4 {U = U} {V = V} inclusion) (interpretFillers4 V W pair fillers)
      ≡ interpretFillers4 U W (LP.restrictTotal4 {U = U} {V = V} {W = W} inclusion pair) (restrictFillers4 {U = U} {V = V} {W = W} inclusion pair fillers)
    interpretationRestriction4 {U = U} {V = V} {W = W} inclusion pair fillers = refl

    interpretationAmbient4 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram4 U V)
      (fillers : WholeFillers4 U V pair) →
      strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv4 U) (interpretFillers4 U V pair fillers)
      ≡ interpretFillers4 U W (LP.mapTotal4 inclusion pair)
        (preFillers4 U V W inclusion pair fillers)
    interpretationAmbient4 U V W inclusion pair fillers = refl

    abstract
      ordinaryProgramFillers4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
        ProgramFillers4 U V pair
      ordinaryProgramFillers4 U V pair = fst (programFillersContr4 U V pair)

      comparisonFillers4 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram4 U V) →
        sourceFillers4 U V pair ≡ normalizeProgramFillers4 U V pair (ordinaryProgramFillers4 U V pair)
      comparisonFillers4 U V pair = isContr→isProp (wholeContractible4 U V pair)
        (sourceFillers4 U V pair) (normalizeProgramFillers4 U V pair (ordinaryProgramFillers4 U V pair))
