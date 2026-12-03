{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Canonical.Boundary.CanonicalExtensionData5 where

-- Generated native environment step 5. Local support is supplied by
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
import Hopf.Carriers.Canonical.Boundary.CanonicalEvaluation4 as Previous
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation5 as Readers

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module S = Cochains.Construction Cell proper inclusive weaken rank
    using (Region; Certificate; Below; includeFaces; Cochain4; Cochain5; Cochain9;
      const4; const5; const9; res4; res5; cochain5; layer5; lower6; lower7; lower8; lower9)
  module E = Readers.Construction.E Cell Cell proper inclusive weaken rank ident
    proper inclusive weaken rank T propT inside X
    using (constEnv4; constEnv5; Env5; lowerEnv5; at5; pathEnv5;
      restrictEnv4; restrictEnv5; makeEnv5; makePair5)
  module Prior = Previous.Construction Cell proper inclusive weaken rank ident
    T propT inside X using (Selection; module P; module Solid)

  Selection : S.Region → Type ℓ
  Selection = Prior.Selection

  drop : {U : S.Region} → S.Cochain9 U X → S.Cochain5 U X
  drop s = S.lower6 (S.lower7 (S.lower8 (S.lower9 (s))))

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module C = Readers.Construction.Solid Cell Cell proper inclusive weaken rank ident
      proper inclusive weaken rank T propT inside X solid
      using (unit; Model5; previous5; choose5; readEnvPair5;
        localEnvironmentPair4; module LocalDomain4; localBoundary4)
    module Lower = Prior.Solid solid
      using (native; comparison; Input; canonical; readback; restriction;
        mapInput; restrictInput; inputProp; reader)

    module At (U : S.Region) (faces : Selection U) (p : Cell) (u : S.Certificate U p) where
      onP : U p
      onP = u p (ident p)
      belowFaces : Selection (S.Below p)
      belowFaces q h = faces q (u q (weaken h))

      localPair : Prior.P.TotalProgram4 (S.Below p) (T p)
      localPair = Prior.P.canonicalTotal4 (S.Below p) (T p) (propT p) (Prior.P.insideImage p)
      localInclusion : (q : Cell) → S.Below p q → T p q
      localInclusion q h = faces p onP q (weaken h)
      localInput : Lower.Input (S.Below p) (T p) localPair localInclusion belowFaces
      localInput = Lower.canonical (S.Below p) (T p) (propT p) localPair localInclusion belowFaces
      localReadback = Lower.readback (S.Below p) (T p) localPair localInclusion belowFaces localInput

      localProjection : NormalizedMap (C.LocalDomain4.unit p)
        (S.const4 (S.Below p) {X = X})
      localProjection = strictPrecomposeNormalized (C.LocalDomain4.unit p) fst
        (S.const4 (S.Below p) {X = X}) (localReadback i0)

      localCanonicalization :
        C.LocalDomain4.boundary p (S.const4 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces) ≡ localProjection
      localCanonicalization i =
        (λ z → fst (Lower.native (S.Below p) belowFaces) (snd (snd z) i)) ,
        snd (Lower.native (S.Below p) belowFaces)

      localTail : localProjection ≡ strictPrecomposeNormalized (C.LocalDomain4.unit p) fst
        (S.const4 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      localTail = cong (strictPrecomposeNormalized (C.LocalDomain4.unit p) fst
        (S.const4 (S.Below p) {X = X})) localReadback

      nativeBoundaryComparison :
        C.LocalDomain4.boundary p (S.const4 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces)
        ≡ strictPrecomposeNormalized (C.LocalDomain4.unit p) fst
            (S.const4 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      nativeBoundaryComparison = Kan.Structure.concatenate (C.LocalDomain4.unit p)
        (S.const4 (S.Below p) {X = X}) localCanonicalization localTail

      targetCell : (r : rank p ≡ 4) → Operators.Operators (S.const9 (T p) {X = X})
        (S.const4 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
      targetCell r = (λ s → S.layer5 (drop s) p r (faces p onP)) , (λ x → refl)

      targetOperator : (r : rank p ≡ 4) → Operators.Operators (C.LocalDomain4.unit p)
        (S.const4 (S.Below p) {X = X})
        (strictPrecomposeNormalized (C.LocalDomain4.unit p) fst
          (S.const4 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion))
      targetOperator r = strictPrecomposeOperators (C.LocalDomain4.unit p) fst
        (S.const4 (S.Below p) {X = X}) (Lower.restriction (S.Below p) (T p) localInclusion)
        (targetCell r)

      nativeOperator : (r : rank p ≡ 4) → Operators.Operators (C.LocalDomain4.unit p)
        (S.const4 (S.Below p) {X = X})
        (C.LocalDomain4.boundary p (S.const4 (S.Below p) {X = X})
          (Lower.native (S.Below p) belowFaces))
      nativeOperator r = Boundary.Construction.prepend (C.LocalDomain4.unit p)
        (S.const4 (S.Below p) {X = X}) nativeBoundaryComparison (targetOperator r)

      comparisonBoundary : (m : C.Model5) → C.localBoundary4 (C.previous5 m) p
        ≡ C.LocalDomain4.boundary p (S.const4 (S.Below p) {X = X})
            (Lower.native (S.Below p) belowFaces)
      comparisonBoundary m = cong (C.LocalDomain4.boundary p (S.const4 (S.Below p) {X = X}))
        (Lower.comparison (C.previous5 m) (S.Below p) belowFaces)

      localComparison : (m : C.Model5) (r : rank p ≡ 4) →
        PathP (λ i → Operators.Operators (C.LocalDomain4.unit p)
          (S.const4 (S.Below p) {X = X}) (comparisonBoundary m i))
          (C.choose5 m p r) (nativeOperator r)
      localComparison m r = Operators.operatorPath (C.LocalDomain4.equivalence p)
        (S.const4 (S.Below p) {X = X}) (comparisonBoundary m) (C.choose5 m p r) (nativeOperator r)

    native : (U : S.Region) → Selection U →
      NormalizedMap (E.constEnv5 U) (S.const5 U {X = X})
    native U faces =
      (λ e → S.cochain5 (fst (Lower.native U faces) (E.lowerEnv5 e))
        (λ p r u → fst (At.nativeOperator U faces p u r)
          (E.at5 e p (u p (ident p)) ,
            E.restrictEnv4 (S.includeFaces u) (E.lowerEnv5 e) , E.pathEnv5 e p r u))) ,
      (λ x k → S.cochain5 (snd (Lower.native U faces) x k)
        (λ p r u → snd (At.nativeOperator U faces p u r) x k))

    comparison : (m : C.Model5) (U : S.Region) (faces : Selection U) → C.readEnvPair5 m U ≡ native U faces
    comparison m U faces i =
      (λ e → S.cochain5 (fst (Lower.comparison (C.previous5 m) U faces i) (E.lowerEnv5 e))
        (λ p r u → fst (At.localComparison U faces p u m r i)
          (E.at5 e p (u p (ident p)) ,
            E.restrictEnv4 (S.includeFaces u) (E.lowerEnv5 e) , E.pathEnv5 e p r u))) ,
      (λ x k → S.cochain5 (snd (Lower.comparison (C.previous5 m) U faces i) x k)
        (λ p r u → snd (At.localComparison U faces p u m r i) x k))

