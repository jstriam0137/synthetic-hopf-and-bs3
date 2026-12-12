{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Tower.CanonicalExtensionData6 where

-- Generated native environment step 6. Local support is supplied by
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
import Hopf.Carriers.Canonical.Tower.CanonicalEvaluation5 as Previous
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation6 as Readers

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module S = Cochains.Construction Cell proper inclusive weaken rank
    using (Region; Certificate; Below; includeFaces; Cochain5; Cochain6; Cochain9;
      const5; const6; const9; res5; res6; cochain6; layer6; lower7; lower8; lower9)
  module E = Readers.Construction.E Cell Cell proper inclusive weaken rank ident
    proper inclusive weaken rank T propT inside X
    using (constEnv5; constEnv6; Env6; lowerEnv6; at6; pathEnv6;
      restrictEnv5; restrictEnv6; makeEnv6; makePair6)
  module Prior = Previous.Construction Cell proper inclusive weaken rank ident
    T propT inside X using (Selection; module P; module Solid)

  Selection : S.Region → Type ℓ
  Selection = Prior.Selection

  drop : {U : S.Region} → S.Cochain9 U X → S.Cochain6 U X
  drop s = S.lower7 (S.lower8 (S.lower9 (s)))

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module C = Readers.Construction.Solid Cell Cell proper inclusive weaken rank ident
      proper inclusive weaken rank T propT inside X solid
      using (unit; Model6; previous6; choose6; readEnvPair6;
        localEnvironmentPair5; module LocalDomain5; localBoundary5)
    module Lower = Prior.Solid solid
      using (native; comparison; Input; canonical; readback; restriction;
        mapInput; restrictInput; inputProp; reader)

    module At (U : S.Region) (faces : Selection U) (p : Cell) (u : S.Certificate U p) where
      onP : U p
      onP = u p (ident p)
      belowFaces : Selection (S.Below p)
      belowFaces q h = faces q (u q (weaken h))

      localPair : Prior.P.TotalProgram5 (S.Below p) (T p)
      localPair = Prior.P.canonicalTotal5 (S.Below p) (T p) (propT p) (Prior.P.insideImage p)
      localInclusion : (q : Cell) → S.Below p q → T p q
      localInclusion q h = faces p onP q (weaken h)
      localInput : Lower.Input (S.Below p) (T p) localPair localInclusion belowFaces
      localInput = Lower.canonical (S.Below p) (T p) (propT p) localPair localInclusion belowFaces
      localReadback = Lower.readback (S.Below p) (T p) localPair localInclusion belowFaces localInput

      localProjection : NormalizedMap (C.LocalDomain5.unit p)
        (S.const5 (S.Below p) {X = X})
      localProjection = strictPrecomposeNormalized (C.LocalDomain5.unit p) fst
        (S.const5 (S.Below p) {X = X}) (localReadback i0)

      localCanonicalization :
        C.LocalDomain5.boundary p (S.const5 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces) ≡ localProjection
      localCanonicalization i =
        (λ z → fst (Lower.native (S.Below p) belowFaces) (snd (snd z) i)) ,
        snd (Lower.native (S.Below p) belowFaces)

      localTail : localProjection ≡ strictPrecomposeNormalized (C.LocalDomain5.unit p) fst
        (S.const5 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      localTail = cong (strictPrecomposeNormalized (C.LocalDomain5.unit p) fst
        (S.const5 (S.Below p) {X = X})) localReadback

      nativeBoundaryComparison :
        C.LocalDomain5.boundary p (S.const5 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces)
        ≡ strictPrecomposeNormalized (C.LocalDomain5.unit p) fst
            (S.const5 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      nativeBoundaryComparison = Kan.Structure.concatenate (C.LocalDomain5.unit p)
        (S.const5 (S.Below p) {X = X}) localCanonicalization localTail

      targetCell : (r : rank p ≡ 5) → Operators.Operators (S.const9 (T p) {X = X})
        (S.const5 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      targetCell r = (λ s → S.layer6 (drop s) p r (faces p onP)) , (λ x → refl)

      targetOperator : (r : rank p ≡ 5) → Operators.Operators (C.LocalDomain5.unit p)
        (S.const5 (S.Below p) {X = X})
        (strictPrecomposeNormalized (C.LocalDomain5.unit p) fst
          (S.const5 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion))
      targetOperator r = strictPrecomposeOperators (C.LocalDomain5.unit p) fst
        (S.const5 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
        (targetCell r)

      nativeOperator : (r : rank p ≡ 5) → Operators.Operators (C.LocalDomain5.unit p)
        (S.const5 (S.Below p) {X = X})
        (C.LocalDomain5.boundary p (S.const5 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces))
      nativeOperator r = Boundary.Construction.prepend (C.LocalDomain5.unit p)
        (S.const5 (S.Below p) {X = X}) nativeBoundaryComparison (targetOperator r)

      comparisonBoundary : (m : C.Model6) → C.localBoundary5 (C.previous6 m) p
        ≡ C.LocalDomain5.boundary p (S.const5 (S.Below p) {X = X})
            (Lower.native (S.Below p) belowFaces)
      comparisonBoundary m = cong (C.LocalDomain5.boundary p (S.const5 (S.Below p) {X = X}))
        (Lower.comparison (C.previous6 m) (S.Below p) belowFaces)

      localComparison : (m : C.Model6) (r : rank p ≡ 5) →
        PathP (λ i → Operators.Operators (C.LocalDomain5.unit p)
          (S.const5 (S.Below p) {X = X}) (comparisonBoundary m i))
          (C.choose6 m p r) (nativeOperator r)
      localComparison m r = Operators.operatorPath (C.LocalDomain5.equivalence p)
        (S.const5 (S.Below p) {X = X}) (comparisonBoundary m) (C.choose6 m p r) (nativeOperator r)

    native : (U : S.Region) → Selection U →
      NormalizedMap (E.constEnv6 U) (S.const6 U {X = X})
    native U faces =
      (λ e → S.cochain6 (fst (Lower.native U faces) (E.lowerEnv6 e))
        (λ p r u → fst (At.nativeOperator U faces p u r)
          (E.at6 e p (u p (ident p)) ,
            E.restrictEnv5 (S.includeFaces u) (E.lowerEnv6 e) , E.pathEnv6 e p r u))) ,
      (λ x k → S.cochain6 (snd (Lower.native U faces) x k)
        (λ p r u → snd (At.nativeOperator U faces p u r) x k))

    comparison : (m : C.Model6) (U : S.Region) (faces : Selection U) → C.readEnvPair6 m U ≡ native U faces
    comparison m U faces i =
      (λ e → S.cochain6 (fst (Lower.comparison (C.previous6 m) U faces i) (E.lowerEnv6 e))
        (λ p r u → fst (At.localComparison U faces p u m r i)
          (E.at6 e p (u p (ident p)) ,
            E.restrictEnv5 (S.includeFaces u) (E.lowerEnv6 e) , E.pathEnv6 e p r u))) ,
      (λ x k → S.cochain6 (snd (Lower.comparison (C.previous6 m) U faces i) x k)
        (λ p r u → snd (At.localComparison U faces p u m r i) x k))

