{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRefinementStructural2RestrictionDataFillers where

-- Retain the program fillers before their normalized interpretation.
-- The dependent ambient cube is pasted over this space, so its top is
-- literally the interpretation of a specified program cube.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Foundations.NormalizedRestrictionDataFillerComparison as Kernel
import Hopf.Carriers.Induction.CarrierRefinementStructural2FillerSquare as Squares
import Hopf.Foundations.ContractibleEndpointSquares as Endpoint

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

  module Base = Squares.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
  module SP = Base.SP
  module LP = Base.LP
  module Small = Base.Small
  module Target = Base.Target

  module Solid (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module S = Base.Solid solidK
    module H = S.H

    ProgramFillers2 : (U : SP.Region) (V : SP.Ambient) → LP.TotalProgram2 U V → Type ℓ
    ProgramFillers2 U V pair = (p : C) (r : rank p ≡ 1) (u : SP.Certificate U p) →
      Kernel.Fillers (H.At.firstPath U V pair p r u) (H.At.tailPath U V pair p r u)

    programFillersContr2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      isContr (ProgramFillers2 U V pair)
    programFillersContr2 U V pair = isContrΠ λ p → isContrΠ λ r → isContrΠ λ u →
      Kernel.fillersContractible (H.At.firstPath U V pair p r u) (H.At.tailPath U V pair p r u)

    ordinaryProgramFillers2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      ProgramFillers2 U V pair
    ordinaryProgramFillers2 U V pair p r u =
      Kernel.ordinary (H.At.firstPath U V pair p r u) (H.At.tailPath U V pair p r u)

    preProgramFillers2 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
      ProgramFillers2 U V pair → ProgramFillers2 U W (LP.mapTotal2 inclusion pair)
    preProgramFillers2 U V W inclusion pair fillers p r u =
      Kernel.mapFiller (SP.mapTotal1 inclusion) (fillers p r u)

    programFillerPath2 : (U : SP.Region) (V W : SP.Ambient)
      (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
      preProgramFillers2 U V W inclusion pair (ordinaryProgramFillers2 U V pair)
      ≡ ordinaryProgramFillers2 U W (LP.mapTotal2 inclusion pair)
    programFillerPath2 U V W inclusion pair i p r u =
      Kernel.ordinaryLift (SP.mapTotal1 inclusion)
        (H.At.firstPath U V pair p r u) (H.At.tailPath U V pair p r u) i

    interpretProgramFillers2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      ProgramFillers2 U V pair → SP.TotalProgram2 U V
    interpretProgramFillers2 U V pair fillers = Base.Base.Cell.translateImage (fst pair) ,
      SP.program2 tt* (λ p r u → fst (fillers p r u))

    normalizeProgramFillers2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V) →
      ProgramFillers2 U V pair → H.WholeFillers2 U V pair
    normalizeProgramFillers2 U V pair fillers p r u =
      Kernel.Structure.changeRight (Target.const9 V {X = X}) (Small.constEnv1 (SP.Below p))
        (cong (Small.makePair1 (SP.Below p) V) (H.At.firstPath U V pair p r u))
        (sym (H.At.localAgrees U V pair p r u))
        (Kernel.mapFiller (Small.makePair1 (SP.Below p) V) (fillers p r u))

    abstract
      targetLift2 : (U : SP.Region) (V W : SP.Ambient)
        (inclusion : SP.Inc V W) (pair : LP.TotalProgram2 U V) →
        cong (normalizeProgramFillers2 U W (LP.mapTotal2 inclusion pair))
          (programFillerPath2 U V W inclusion pair)
        ≡ H.targetFillerPath2 U V W inclusion pair
      targetLift2 U V W inclusion pair = refl

      interpretNormalize2 : (U : SP.Region) (V : SP.Ambient) (pair : LP.TotalProgram2 U V)
        (fillers : ProgramFillers2 U V pair) →
        H.interpretFillers2 U V pair (normalizeProgramFillers2 U V pair fillers)
        ≡ Small.makePair2 U V (interpretProgramFillers2 U V pair fillers)
      interpretNormalize2 U V pair fillers = refl

    module AmbientCube (U : SP.Region) (V W Z : SP.Ambient)
      (first : SP.Inc V W) (second : SP.Inc W Z) (pair : LP.TotalProgram2 U V) where
      combined : SP.Inc V Z
      combined d v = second d (first d v)

      directPair = LP.mapTotal2 combined pair
      PF = ProgramFillers2 U Z directPair
      FF = H.WholeFillers2 U Z directPair
      normalize = normalizeProgramFillers2 U Z directPair
      program = interpretProgramFillers2 U Z directPair
      interpret = H.interpretFillers2 U Z directPair
      source = H.sourceFillers2 U Z directPair

      oldTarget : PF
      oldTarget = preProgramFillers2 U V Z combined pair (ordinaryProgramFillers2 U V pair)

      firstEdge = cong (preProgramFillers2 U W Z second (LP.mapTotal2 first pair))
        (programFillerPath2 U V W first pair)
      secondEdge = programFillerPath2 U W Z second (LP.mapTotal2 first pair)
      wholeEdge = programFillerPath2 U V Z combined pair

      prefixCube : PathP (λ i → secondEdge (~ i) ≡ oldTarget)
        (sym wholeEdge) (sym firstEdge)
      prefixCube i j p r u = Endpoint.pathOverSquare
        (Kernel.fillersContractible (H.At.firstPath U Z directPair p r u)
          (H.At.tailPath U Z directPair p r u))
        (λ z → secondEdge (~ z) p r u) (λ _ → oldTarget p r u)
        (λ z → wholeEdge (~ z) p r u) (λ z → firstEdge (~ z) p r u) i j

      near : (i : I) → source ≡ normalize (secondEdge (~ i))
      near i = S.ambientFillerSquare2 U W Z second (LP.mapTotal2 first pair) i

      far : source ≡ normalize oldTarget
      far = cong (H.preFillers2 U V Z combined pair) (H.comparisonFillers2 U V pair)

      wholeSquare : PathP (λ i → source ≡ normalize (prefixCube i0 i)) (near i0) far
      wholeSquare = S.ambientFillerSquare2 U V Z combined pair

      mappedSquare : PathP (λ i → source ≡ normalize (prefixCube i1 i)) (near i1) far
      mappedSquare i k = H.preFillers2 U W Z second (LP.mapTotal2 first pair)
        (S.ambientFillerSquare2 U V W first pair i k)

      fillerCube : PathP
        (λ i → PathP (λ j → source ≡ normalize (prefixCube i j)) (near i) far)
        wholeSquare mappedSquare
      fillerCube i j k p r u = Endpoint.Construction.squareFamilyPath
        (H.At.contractible U Z directPair p r u) (source p r u)
        (λ t z → normalize (prefixCube t z) p r u)
        (λ t z → near t z p r u) (λ _ z → far z p r u)
        (λ t z → wholeSquare t z p r u) (λ t z → mappedSquare t z p r u) i j k

      programCube2 : PathP
        (λ i → Base.Base.structuralAmbient2 second (LP.mapTotal2 first pair) i
          ≡ SP.mapTotal2 combined (Base.Base.structuralTotal2 pair))
        (Base.Base.structuralAmbient2 combined pair)
        (cong (SP.mapTotal2 second) (Base.Base.structuralAmbient2 first pair))
      programCube2 i j = program (prefixCube i j)

      ambientCube2 : PathP
        (λ i → PathP (λ j → H.directPair2 U Z directPair
          ≡ Small.makePair2 U Z (programCube2 i j))
            (S.ambientSquare2 U W Z second (LP.mapTotal2 first pair) i)
            (cong (strictPrecomposeNormalized (Target.const9 Z {X = X})
              (Target.res9 combined {X = X}) (Small.constEnv2 U))
              (H.directFactorization2 U V pair)))
        (S.ambientSquare2 U V Z combined pair)
        (λ i j → strictPrecomposeNormalized (Target.const9 Z {X = X})
          (Target.res9 second {X = X}) (Small.constEnv2 U)
          (S.ambientSquare2 U V W first pair i j))
      ambientCube2 i j k = interpret (fillerCube i j k)
