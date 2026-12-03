{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementStructural2Filler where

-- Factor carrier change through the actual environment constructor.
-- The ambient target region is only proposition-valued: it is not
-- assumed solid.  Program uniqueness is used only before interpretation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap; normalizedMapsContractible)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Carriers.Induction.CarrierRestrictionData2 as Programs
import Hopf.Carriers.Induction.CarrierExtensionData2 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataNormalizedView2 as View
import Hopf.Carriers.Induction.CarrierRestrictionDataPathComposition1 as PathComposition
import Hopf.Carriers.Induction.CarrierRefinementCanonicalCell2 as Cells
import Hopf.Carriers.Induction.CarrierRefinementExtensionData2 as Refinement
import Hopf.Carriers.Induction.CarrierRefinementCanonical1 as Previous
import Hopf.Foundations.NormalizedRestrictionDataFillerComparison as Kernel
import Hopf.Foundations.NormalizedFillerProjection as Projection
import Hopf.Foundations.CorrectedPathComposition as Pasting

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
  module LP = Programs.Construction C D pr le weak rank ident K propK insideK
  module Small = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module Large = Environments.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
  module Target = Small.Target
  module V2 = View.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module Paths = PathComposition.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module Cell = Cells.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
  open Cell using (translateImage; translateTotal1; localLeft1; localProgram1;
    translatedCellPath1; translatedCellAgrees1)

  structuralTotal2 : {U : SP.Region} {V : SP.Ambient} →
    LP.TotalProgram2 U V → SP.TotalProgram2 U V
  structuralTotal2 pair = translateImage (fst pair) , SP.program2 tt*
    (λ p r u → cong translateTotal1 (LP.cellProgram2 (snd pair) p r u)
      ∙ cong (SP.mapTotal1 (LP.cellInclusion (fst pair) u)) (localProgram1 p))

  structuralSource2 : {U V : SP.Region} {W : SP.Ambient}
    (inclusion : SP.Include U V) (pair : LP.TotalProgram2 V W) →
    SP.restrictTotal2 inclusion (structuralTotal2 pair)
    ≡ structuralTotal2 (LP.restrictTotal2 inclusion pair)
  structuralSource2 inclusion pair = refl

  structuralAmbient2 : {U : SP.Region} {V W : SP.Ambient}
    (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
    structuralTotal2 (LP.mapTotal2 inclusion pair)
    ≡ SP.mapTotal2 inclusion (structuralTotal2 pair)
  structuralAmbient2 inclusion pair i =
    SP.composeImage inclusion (translateImage (fst pair)) , SP.program2 tt*
      (λ p r u → sym (cong-∙ (SP.mapTotal1 inclusion)
        (cong translateTotal1 (LP.cellProgram2 (snd pair) p r u))
        (cong (SP.mapTotal1 (LP.cellInclusion (fst pair) u)) (localProgram1 p))) i)

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module R = Refinement.Construction.Solid C D pr le weak rank ident tf tl tw dim
      T K propT propK insideT insideK j X solidK
    module Local = Cell.Solid solidK

    directPair2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      NormalizedMap (Target.const9 V {X = X}) (Small.constEnv2 U)
    directPair2 U V pair =
      (λ s → R.refine2 U (Large.makeEnv2 U V pair s)) , R.keep2 U

    module At (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V)
      (p : C) (r : rank p ≡ 1) (u : SP.Certificate U p) where
      module F = Kernel.Structure (Target.const9 V {X = X}) (Small.constEnv1 (SP.Below p))

      firstPath = cong translateTotal1 (LP.cellProgram2 (snd pair) p r u)
      tailPath = cong (SP.mapTotal1 (LP.cellInclusion (fst pair) u)) (localProgram1 p)

      pre : NormalizedMap (Target.const9 (K p) {X = X}) (Small.constEnv1 (SP.Below p)) →
        NormalizedMap (Target.const9 V {X = X}) (Small.constEnv1 (SP.Below p))
      pre = strictPrecomposeNormalized (Target.const9 V {X = X})
        (Target.res9 (LP.cellInclusion (fst pair) u) {X = X}) (Small.constEnv1 (SP.Below p))

      local = cong pre (R.localComparison1 p)
      localAgrees = cong (cong pre) (Local.localComparisonIsProgram1 p)

      Fillers : Type ℓ
      Fillers = Kernel.Fillers (cong (Small.makePair1 (SP.Below p) V) firstPath) local

      contractible : isContr Fillers
      contractible = Kernel.fillersContractible
        (cong (Small.makePair1 (SP.Below p) V) firstPath) local

      source : Fillers
      source = F.source (Small.makePair1 (SP.Below p) V) firstPath tailPath local

      target : Fillers
      target = F.target (Small.makePair1 (SP.Below p) V) firstPath tailPath local localAgrees

      comparison : source ≡ target
      comparison = F.fillerComparison (Small.makePair1 (SP.Below p) V)
        firstPath tailPath local localAgrees

    WholeFillers2 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram2 U V → Type ℓ
    WholeFillers2 U V pair = (p : C) (r : rank p ≡ 1) (u : SP.Certificate U p) →
      At.Fillers U V pair p r u

    wholeContractible2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      isContr (WholeFillers2 U V pair)
    wholeContractible2 U V pair = isContrΠ λ p → isContrΠ λ r → isContrΠ λ u →
      At.contractible U V pair p r u

    sourceFillers2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      WholeFillers2 U V pair
    sourceFillers2 U V pair p r u = At.source U V pair p r u

    targetFillers2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      WholeFillers2 U V pair
    targetFillers2 U V pair p r u = At.target U V pair p r u

    comparisonFillers2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      sourceFillers2 U V pair ≡ targetFillers2 U V pair
    comparisonFillers2 U V pair i p r u = At.comparison U V pair p r u i

    interpretFillers2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      WholeFillers2 U V pair → NormalizedMap (Target.const9 V {X = X}) (Small.constEnv2 U)
    interpretFillers2 U V pair fillers = V2.assemble2 (Target.const9 V {X = X}) U
      (fst (V2.analyze2 (Target.const9 V {X = X}) U (directPair2 U V pair)) ,
        (λ p r u → fst (fillers p r u)))

    directFactorization2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      directPair2 U V pair ≡ Small.makePair2 U V (structuralTotal2 pair)
    directFactorization2 U V pair =
      cong (interpretFillers2 U V pair) (comparisonFillers2 U V pair)

    preFillers2 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
      WholeFillers2 U V pair → WholeFillers2 U W (LP.mapTotal2 inclusion pair)
    preFillers2 U V W inclusion pair fillers p r u = Kernel.mapFiller
      (strictPrecomposeNormalized (Target.const9 W {X = X})
        (Target.res9 inclusion {X = X}) (Small.constEnv1 (SP.Below p))) (fillers p r u)

    targetFillerPath2 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
      preFillers2 U V W inclusion pair (targetFillers2 U V pair)
      ≡ targetFillers2 U W (LP.mapTotal2 inclusion pair)
    targetFillerPath2 U V W inclusion pair i p r u =
      Kernel.Structure.targetProgramPath (Target.const9 W {X = X})
        (Small.constEnv1 (SP.Below p))
        (SP.mapTotal1 inclusion) (Small.makePair1 (SP.Below p) W)
        (At.firstPath U V pair p r u) (At.tailPath U V pair p r u)
        (At.local U W (LP.mapTotal2 inclusion pair) p r u)
        (At.localAgrees U W (LP.mapTotal2 inclusion pair) p r u) i

    abstract
      ambientFillerLift2 : (U : SP.Region) (V W : SP.Ambient)
        (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
        cong (preFillers2 U V W inclusion pair) (comparisonFillers2 U V pair)
        ≡ comparisonFillers2 U W (LP.mapTotal2 inclusion pair)
          ∙ sym (targetFillerPath2 U V W inclusion pair)
      ambientFillerLift2 U V W inclusion pair = isProp→isSet
        (isContr→isProp (wholeContractible2 U W (LP.mapTotal2 inclusion pair)))
        (sourceFillers2 U W (LP.mapTotal2 inclusion pair))
        (preFillers2 U V W inclusion pair (targetFillers2 U V pair)) _ _

      preFactorizationLift2 : (U : SP.Region) (V W : SP.Ambient)
        (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
        cong (strictPrecomposeNormalized (Target.const9 W {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv2 U))
          (directFactorization2 U V pair)
        ≡ cong (interpretFillers2 U W (LP.mapTotal2 inclusion pair))
            (cong (preFillers2 U V W inclusion pair) (comparisonFillers2 U V pair))
      preFactorizationLift2 U V W inclusion pair = refl

      targetProjection2 : (U : SP.Region) (V W : SP.Ambient)
        (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
        cong (interpretFillers2 U W (LP.mapTotal2 inclusion pair))
          (sym (targetFillerPath2 U V W inclusion pair))
        ≡ cong (Small.makePair2 U W) (structuralAmbient2 inclusion pair)
      targetProjection2 U V W inclusion pair a b =
        V2.assemble2 (Target.const9 W {X = X}) U
          (fst (V2.analyze2 (Target.const9 W {X = X}) U
             (directPair2 U W (LP.mapTotal2 inclusion pair))) ,
           (λ p r u → Projection.Structure.targetTop
             (Target.const9 W {X = X}) (Small.constEnv1 (SP.Below p))
             (SP.mapTotal1 inclusion) (Small.makePair1 (SP.Below p) W)
             (At.firstPath U V pair p r u) (At.tailPath U V pair p r u)
             (At.local U W (LP.mapTotal2 inclusion pair) p r u)
             (At.localAgrees U W (LP.mapTotal2 inclusion pair) p r u) a (~ b)))

      directAmbient2 : (U : SP.Region) (V W : SP.Ambient)
        (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
        cong (strictPrecomposeNormalized (Target.const9 W {X = X})
          (Target.res9 inclusion {X = X}) (Small.constEnv2 U))
          (directFactorization2 U V pair)
        ≡ directFactorization2 U W (LP.mapTotal2 inclusion pair)
          ∙ cong (Small.makePair2 U W) (structuralAmbient2 inclusion pair)
      directAmbient2 U V W inclusion pair =
        preFactorizationLift2 U V W inclusion pair
        ∙ Pasting.project (interpretFillers2 U W (LP.mapTotal2 inclusion pair))
            (cong (preFillers2 U V W inclusion pair) (comparisonFillers2 U V pair))
            (comparisonFillers2 U W (LP.mapTotal2 inclusion pair))
            (targetFillerPath2 U V W inclusion pair)
            (ambientFillerLift2 U V W inclusion pair)
        ∙ cong (directFactorization2 U W (LP.mapTotal2 inclusion pair) ∙_)
            (targetProjection2 U V W inclusion pair)

      directSource2 : {U V : SP.Region} (inclusion : SP.Include U V)
        (W : SP.Ambient) (pair : LP.TotalProgram2 V W) →
        cong (postcomposeNormalized (Target.const9 W {X = X})
          (Small.constEnv2 V) (Small.restrictEnv2 inclusion))
          (directFactorization2 V W pair)
        ≡ directFactorization2 U W (LP.restrictTotal2 inclusion pair)
      directSource2 inclusion W pair = refl
