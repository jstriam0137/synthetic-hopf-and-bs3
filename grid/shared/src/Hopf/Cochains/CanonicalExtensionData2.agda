{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.CanonicalExtensionData2 where

-- Generated native environment step 2. Local support is supplied by
-- the actual source certificate. Complete operators preserve the lower
-- comparison and its normalization on every matching face.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized; strictPrecomposeOperators)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Foundations.NormalizedCellOperators as Operators
import Hopf.Foundations.NormalizedKan as Kan
import Hopf.Foundations.NormalizedOperatorBoundaryPath as Boundary
import Hopf.Cochains.CanonicalEvaluation1 as Previous
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation2 as Readers

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module S = Cochains.Construction Cell proper inclusive weaken rank
    using (Region; Certificate; Below; includeFaces; Cochain1; Cochain2; Cochain9;
      const1; const2; const9; res1; res2; cochain2; layer2; lower3; lower4; lower5; lower6; lower7; lower8; lower9)
  module E = Readers.Construction.E Cell Cell proper inclusive weaken rank ident
    proper inclusive weaken rank T propT inside X
    using (constEnv1; constEnv2; Env2; lowerEnv2; at2; pathEnv2;
      restrictEnv1; restrictEnv2; makeEnv2; makePair2)
  module Prior = Previous.Construction Cell proper inclusive weaken rank ident
    T propT inside X using (Selection; module P; module Solid)

  Selection : S.Region → Type ℓ
  Selection = Prior.Selection

  drop : {U : S.Region} → S.Cochain9 U X → S.Cochain2 U X
  drop s = S.lower3 (S.lower4 (S.lower5 (S.lower6 (S.lower7 (S.lower8 (S.lower9 (s)))))))

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module C = Readers.Construction.Solid Cell Cell proper inclusive weaken rank ident
      proper inclusive weaken rank T propT inside X solid
      using (unit; Model2; previous2; choose2; readEnvPair2;
        localEnvironmentPair1; module LocalDomain1; localBoundary1)
    module Lower = Prior.Solid solid
      using (native; comparison; Input; canonical; readback; restriction;
        mapInput; restrictInput; inputProp; mapReadback; sourceReadback)

    module At (U : S.Region) (faces : Selection U) (p : Cell) (u : S.Certificate U p) where
      onP : U p
      onP = u p (ident p)
      belowFaces : Selection (S.Below p)
      belowFaces q h = faces q (u q (weaken h))

      localPair : Prior.P.TotalProgram1 (S.Below p) (T p)
      localPair = Prior.P.canonicalTotal1 (S.Below p) (T p) (propT p) (Prior.P.insideImage p)
      localInclusion : (q : Cell) → S.Below p q → T p q
      localInclusion q h = faces p onP q (weaken h)
      localInput : Lower.Input (S.Below p) (T p) localPair localInclusion belowFaces
      localInput = Lower.canonical (S.Below p) (T p) (propT p) localPair localInclusion belowFaces
      localReadback = Lower.readback (S.Below p) (T p) localPair localInclusion belowFaces localInput

      localProjection : NormalizedMap (C.LocalDomain1.unit p)
        (S.const1 (S.Below p) {X = X})
      localProjection = strictPrecomposeNormalized (C.LocalDomain1.unit p) fst
        (S.const1 (S.Below p) {X = X}) (localReadback i0)

      localCanonicalization :
        C.LocalDomain1.boundary p (S.const1 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces) ≡ localProjection
      localCanonicalization i =
        (λ z → fst (Lower.native (S.Below p) belowFaces) (snd (snd z) i)) ,
        snd (Lower.native (S.Below p) belowFaces)

      localTail : localProjection ≡ strictPrecomposeNormalized (C.LocalDomain1.unit p) fst
        (S.const1 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      localTail = cong (strictPrecomposeNormalized (C.LocalDomain1.unit p) fst
        (S.const1 (S.Below p) {X = X})) localReadback

      nativeBoundaryComparison :
        C.LocalDomain1.boundary p (S.const1 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces)
        ≡ strictPrecomposeNormalized (C.LocalDomain1.unit p) fst
            (S.const1 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      nativeBoundaryComparison = Kan.Structure.concatenate (C.LocalDomain1.unit p)
        (S.const1 (S.Below p) {X = X}) localCanonicalization localTail

      targetCell : (r : rank p ≡ 1) → Operators.Operators (S.const9 (T p) {X = X})
        (S.const1 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      targetCell r = (λ s → S.layer2 (drop s) p r (faces p onP)) , (λ x → refl)

      targetOperator : (r : rank p ≡ 1) → Operators.Operators (C.LocalDomain1.unit p)
        (S.const1 (S.Below p) {X = X})
        (strictPrecomposeNormalized (C.LocalDomain1.unit p) fst
          (S.const1 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion))
      targetOperator r = strictPrecomposeOperators (C.LocalDomain1.unit p) fst
        (S.const1 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
        (targetCell r)

      nativeOperator : (r : rank p ≡ 1) → Operators.Operators (C.LocalDomain1.unit p)
        (S.const1 (S.Below p) {X = X})
        (C.LocalDomain1.boundary p (S.const1 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces))
      nativeOperator r = Boundary.Construction.prepend (C.LocalDomain1.unit p)
        (S.const1 (S.Below p) {X = X}) nativeBoundaryComparison (targetOperator r)

      comparisonBoundary : (m : C.Model2) → C.localBoundary1 (C.previous2 m) p
        ≡ C.LocalDomain1.boundary p (S.const1 (S.Below p) {X = X})
            (Lower.native (S.Below p) belowFaces)
      comparisonBoundary m = cong (C.LocalDomain1.boundary p (S.const1 (S.Below p) {X = X}))
        (Lower.comparison (C.previous2 m) (S.Below p) belowFaces)

      localComparison : (m : C.Model2) (r : rank p ≡ 1) →
        PathP (λ i → Operators.Operators (C.LocalDomain1.unit p)
          (S.const1 (S.Below p) {X = X}) (comparisonBoundary m i))
          (C.choose2 m p r) (nativeOperator r)
      localComparison m r = Operators.operatorPath (C.LocalDomain1.equivalence p)
        (S.const1 (S.Below p) {X = X}) (comparisonBoundary m) (C.choose2 m p r) (nativeOperator r)

    native : (U : S.Region) → Selection U →
      NormalizedMap (E.constEnv2 U) (S.const2 U {X = X})
    native U faces =
      (λ e → S.cochain2 (fst (Lower.native U faces) (E.lowerEnv2 e))
        (λ p r u → fst (At.nativeOperator U faces p u r)
          (E.at2 e p (u p (ident p)) ,
            E.restrictEnv1 (S.includeFaces u) (E.lowerEnv2 e) , E.pathEnv2 e p r u))) ,
      (λ x k → S.cochain2 (snd (Lower.native U faces) x k)
        (λ p r u → snd (At.nativeOperator U faces p u r) x k))

    comparison : (m : C.Model2) (U : S.Region) (faces : Selection U) → C.readEnvPair2 m U ≡ native U faces
    comparison m U faces i =
      (λ e → S.cochain2 (fst (Lower.comparison (C.previous2 m) U faces i) (E.lowerEnv2 e))
        (λ p r u → fst (At.localComparison U faces p u m r i)
          (E.at2 e p (u p (ident p)) ,
            E.restrictEnv1 (S.includeFaces u) (E.lowerEnv2 e) , E.pathEnv2 e p r u))) ,
      (λ x k → S.cochain2 (snd (Lower.comparison (C.previous2 m) U faces i) x k)
        (λ p r u → snd (At.localComparison U faces p u m r i) x k))

    nativeSource : {U V : S.Region} (j : (p : Cell) → U p → V p) (faces : Selection V) →
      postcomposeNormalized (E.constEnv2 V) (S.const2 V {X = X}) (S.res2 j {X = X}) (native V faces)
      ≡ strictPrecomposeNormalized (E.constEnv2 V) (E.restrictEnv2 j)
          (S.const2 U {X = X}) (native U (λ p u → faces p (j p u)))
    nativeSource j faces = refl

    comparisonSource : (m : C.Model2) {U V : S.Region}
      (j : (p : Cell) → U p → V p) (faces : Selection V) →
      cong (postcomposeNormalized (E.constEnv2 V) (S.const2 V {X = X}) (S.res2 j {X = X}))
        (comparison m V faces)
      ≡ cong (strictPrecomposeNormalized (E.constEnv2 V) (E.restrictEnv2 j)
          (S.const2 U {X = X})) (comparison m U (λ p u → faces p (j p u)))
    comparisonSource m j faces = refl
