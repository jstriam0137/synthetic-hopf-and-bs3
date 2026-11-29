{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.CanonicalExtensionData4 where

-- Generated native environment step 4. Local support is supplied by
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
import Hopf.Cochains.CanonicalEvaluation3 as Previous
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation4 as Readers

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module S = Cochains.Construction Cell proper inclusive weaken rank
    using (Region; Certificate; Below; includeFaces; Cochain3; Cochain4; Cochain9;
      const3; const4; const9; res3; res4; cochain4; layer4; lower5; lower6; lower7; lower8; lower9)
  module E = Readers.Construction.E Cell Cell proper inclusive weaken rank ident
    proper inclusive weaken rank T propT inside X
    using (constEnv3; constEnv4; Env4; lowerEnv4; at4; pathEnv4;
      restrictEnv3; restrictEnv4; makeEnv4; makePair4)
  module Prior = Previous.Construction Cell proper inclusive weaken rank ident
    T propT inside X using (Selection; module P; module Solid)

  Selection : S.Region → Type ℓ
  Selection = Prior.Selection

  drop : {U : S.Region} → S.Cochain9 U X → S.Cochain4 U X
  drop s = S.lower5 (S.lower6 (S.lower7 (S.lower8 (S.lower9 (s)))))

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module C = Readers.Construction.Solid Cell Cell proper inclusive weaken rank ident
      proper inclusive weaken rank T propT inside X solid
      using (unit; Model4; previous4; choose4; readEnvPair4;
        localEnvironmentPair3; module LocalDomain3; localBoundary3)
    module Lower = Prior.Solid solid
      using (native; comparison; Input; canonical; readback; restriction;
        mapInput; restrictInput; inputProp; reader)

    module At (U : S.Region) (faces : Selection U) (p : Cell) (u : S.Certificate U p) where
      onP : U p
      onP = u p (ident p)
      belowFaces : Selection (S.Below p)
      belowFaces q h = faces q (u q (weaken h))

      localPair : Prior.P.TotalProgram3 (S.Below p) (T p)
      localPair = Prior.P.canonicalTotal3 (S.Below p) (T p) (propT p) (Prior.P.insideImage p)
      localInclusion : (q : Cell) → S.Below p q → T p q
      localInclusion q h = faces p onP q (weaken h)
      localInput : Lower.Input (S.Below p) (T p) localPair localInclusion belowFaces
      localInput = Lower.canonical (S.Below p) (T p) (propT p) localPair localInclusion belowFaces
      localReadback = Lower.readback (S.Below p) (T p) localPair localInclusion belowFaces localInput

      localProjection : NormalizedMap (C.LocalDomain3.unit p)
        (S.const3 (S.Below p) {X = X})
      localProjection = strictPrecomposeNormalized (C.LocalDomain3.unit p) fst
        (S.const3 (S.Below p) {X = X}) (localReadback i0)

      localCanonicalization :
        C.LocalDomain3.boundary p (S.const3 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces) ≡ localProjection
      localCanonicalization i =
        (λ z → fst (Lower.native (S.Below p) belowFaces) (snd (snd z) i)) ,
        snd (Lower.native (S.Below p) belowFaces)

      localTail : localProjection ≡ strictPrecomposeNormalized (C.LocalDomain3.unit p) fst
        (S.const3 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      localTail = cong (strictPrecomposeNormalized (C.LocalDomain3.unit p) fst
        (S.const3 (S.Below p) {X = X})) localReadback

      nativeBoundaryComparison :
        C.LocalDomain3.boundary p (S.const3 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces)
        ≡ strictPrecomposeNormalized (C.LocalDomain3.unit p) fst
            (S.const3 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      nativeBoundaryComparison = Kan.Structure.concatenate (C.LocalDomain3.unit p)
        (S.const3 (S.Below p) {X = X}) localCanonicalization localTail

      targetCell : (r : rank p ≡ 3) → Operators.Operators (S.const9 (T p) {X = X})
        (S.const3 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      targetCell r = (λ s → S.layer4 (drop s) p r (faces p onP)) , (λ x → refl)

      targetOperator : (r : rank p ≡ 3) → Operators.Operators (C.LocalDomain3.unit p)
        (S.const3 (S.Below p) {X = X})
        (strictPrecomposeNormalized (C.LocalDomain3.unit p) fst
          (S.const3 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion))
      targetOperator r = strictPrecomposeOperators (C.LocalDomain3.unit p) fst
        (S.const3 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
        (targetCell r)

      nativeOperator : (r : rank p ≡ 3) → Operators.Operators (C.LocalDomain3.unit p)
        (S.const3 (S.Below p) {X = X})
        (C.LocalDomain3.boundary p (S.const3 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces))
      nativeOperator r = Boundary.Construction.prepend (C.LocalDomain3.unit p)
        (S.const3 (S.Below p) {X = X}) nativeBoundaryComparison (targetOperator r)

      comparisonBoundary : (m : C.Model4) → C.localBoundary3 (C.previous4 m) p
        ≡ C.LocalDomain3.boundary p (S.const3 (S.Below p) {X = X})
            (Lower.native (S.Below p) belowFaces)
      comparisonBoundary m = cong (C.LocalDomain3.boundary p (S.const3 (S.Below p) {X = X}))
        (Lower.comparison (C.previous4 m) (S.Below p) belowFaces)

      localComparison : (m : C.Model4) (r : rank p ≡ 3) →
        PathP (λ i → Operators.Operators (C.LocalDomain3.unit p)
          (S.const3 (S.Below p) {X = X}) (comparisonBoundary m i))
          (C.choose4 m p r) (nativeOperator r)
      localComparison m r = Operators.operatorPath (C.LocalDomain3.equivalence p)
        (S.const3 (S.Below p) {X = X}) (comparisonBoundary m) (C.choose4 m p r) (nativeOperator r)

    native : (U : S.Region) → Selection U →
      NormalizedMap (E.constEnv4 U) (S.const4 U {X = X})
    native U faces =
      (λ e → S.cochain4 (fst (Lower.native U faces) (E.lowerEnv4 e))
        (λ p r u → fst (At.nativeOperator U faces p u r)
          (E.at4 e p (u p (ident p)) ,
            E.restrictEnv3 (S.includeFaces u) (E.lowerEnv4 e) , E.pathEnv4 e p r u))) ,
      (λ x k → S.cochain4 (snd (Lower.native U faces) x k)
        (λ p r u → snd (At.nativeOperator U faces p u r) x k))

    comparison : (m : C.Model4) (U : S.Region) (faces : Selection U) → C.readEnvPair4 m U ≡ native U faces
    comparison m U faces i =
      (λ e → S.cochain4 (fst (Lower.comparison (C.previous4 m) U faces i) (E.lowerEnv4 e))
        (λ p r u → fst (At.localComparison U faces p u m r i)
          (E.at4 e p (u p (ident p)) ,
            E.restrictEnv3 (S.includeFaces u) (E.lowerEnv4 e) , E.pathEnv4 e p r u))) ,
      (λ x k → S.cochain4 (snd (Lower.comparison (C.previous4 m) U faces i) x k)
        (λ p r u → snd (At.localComparison U faces p u m r i) x k))

    nativeSource : {U V : S.Region} (j : (p : Cell) → U p → V p) (faces : Selection V) →
      postcomposeNormalized (E.constEnv4 V) (S.const4 V {X = X}) (S.res4 j {X = X}) (native V faces)
      ≡ strictPrecomposeNormalized (E.constEnv4 V) (E.restrictEnv4 j)
          (S.const4 U {X = X}) (native U (λ p u → faces p (j p u)))
    nativeSource j faces = refl

    comparisonSource : (m : C.Model4) {U V : S.Region}
      (j : (p : Cell) → U p → V p) (faces : Selection V) →
      cong (postcomposeNormalized (E.constEnv4 V) (S.const4 V {X = X}) (S.res4 j {X = X}))
        (comparison m V faces)
      ≡ cong (strictPrecomposeNormalized (E.constEnv4 V) (E.restrictEnv4 j)
          (S.const4 U {X = X})) (comparison m U (λ p u → faces p (j p u)))
    comparisonSource m j faces = refl
