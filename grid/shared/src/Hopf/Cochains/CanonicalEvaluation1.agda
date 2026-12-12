{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.CanonicalEvaluation1 where

-- First stage of the supported native-reader induction. The retained
-- input consists only of target-membership certificate paths. Its
-- interpretation is the complete normalized cochain comparison.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Foundations.NormalizedCellOperators as Operators
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation1 as Readers
import Hopf.Carriers.Induction.CarrierRestrictionData1 as Programs

module Construction {ℓ : Level} (Cell : Type ℓ)
  (proper inclusive : Cell → Cell → Type ℓ)
  (weaken : {p q : Cell} → proper p q → inclusive p q)
  (rank : Cell → ℕ) (ident : (p : Cell) → inclusive p p)
  (T : Cell → Cell → Type ℓ)
  (propT : (p q : Cell) → isProp (T p q))
  (inside : (q p : Cell) → proper q p → (d : Cell) → T q d → T p d)
  (X : Type ℓ) where
  module S = Cochains.Construction Cell proper inclusive weaken rank
    using (Region; Certificate; Below; includeFaces; mapCertificate;
      Cochain0; Cochain1; Cochain9; cochain1; layer1; const0; const1; const9; res1; res9;
      lower2; lower3; lower4; lower5; lower6; lower7; lower8; lower9)
  module R = Readers.Construction Cell Cell proper inclusive weaken rank ident
    proper inclusive weaken rank T propT inside X using (module E; module Solid)
  module E = R.E
  module P = Programs.Construction Cell Cell proper inclusive weaken rank ident
    T propT inside
    using (TotalProgram1; canonicalTotal1; mapTotal1; restrictTotal1; insideImage)

  Selection : S.Region → Type ℓ
  Selection U = (p : Cell) → U p → S.Certificate (T p) p

  drop : {U : S.Region} → S.Cochain9 U X → S.Cochain1 U X
  drop s = S.lower2 (S.lower3 (S.lower4 (S.lower5
    (S.lower6 (S.lower7 (S.lower8 (S.lower9 s)))))))

  module Solid (solid : (p : Cell) → isEquiv (S.const9 (T p) {X = X})) where
    module C = R.Solid solid

    module At (U : S.Region) (faces : Selection U) (p : Cell) (onP : U p) (r : rank p ≡ 0) where
      nativeOperator : C.Choices0 p
      nativeOperator = (λ s → S.layer1 (drop s) p r (faces p onP)) , (λ x → refl)

      comparison : (m : C.Model1) → m p r ≡ nativeOperator
      comparison m = isContr→isProp
        (Operators.Solid.operatorsContractible (C.unit p)
          (S.const0 (S.Below p) {X = X}) (C.localBoundary0 p)) (m p r) nativeOperator

    native : (U : S.Region) → Selection U →
      NormalizedMap (E.constEnv1 U) (S.const1 U {X = X})
    native U faces =
      (λ e → S.cochain1 tt* (λ p r u → fst (At.nativeOperator U faces p (u p (ident p)) r)
        (E.at1 e p (u p (ident p))))) , (λ x → refl)

    comparison : (m : C.Model1) (U : S.Region) (faces : Selection U) →
      C.readEnvPair1 m U ≡ native U faces
    comparison m U faces i =
      (λ e → S.cochain1 tt* (λ p r u → fst (At.comparison U faces p (u p (ident p)) r m i)
        (E.at1 e p (u p (ident p))))) ,
      (λ x k → S.cochain1 tt* (λ p r u → snd (At.comparison U faces p (u p (ident p)) r m i) x k))

    Input : (U V : S.Region) → P.TotalProgram1 U V →
      ((p : Cell) → U p → V p) → Selection U → Type ℓ
    Input U V pair inclusion faces = (p : Cell) → rank p ≡ 0 → (u : S.Certificate U p) →
      Path (S.Certificate V p)
        (λ q h → fst pair p (u p (ident p)) q (faces p (u p (ident p)) q h))
        (λ q h → inclusion q (u q h))

    inputProp : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
      (pair : P.TotalProgram1 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      isProp (Input U V pair inclusion faces)
    inputProp U V propV pair inclusion faces = isPropΠ λ p → isPropΠ λ r → isPropΠ λ u →
      isProp→isSet (isPropΠ (λ q → isPropΠ (λ h → propV q))) _ _

    canonical : (U V : S.Region) (propV : (p : Cell) → isProp (V p))
      (pair : P.TotalProgram1 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Input U V pair inclusion faces
    canonical U V propV pair inclusion faces p r u i q h = propV q
      (fst pair p (u p (ident p)) q (faces p (u p (ident p)) q h))
      (inclusion q (u q h)) i

    mapInput : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (pair : P.TotalProgram1 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Input U V pair inclusion faces →
      Input U W (P.mapTotal1 j pair) (λ p u → j p (inclusion p u)) faces
    mapInput j pair inclusion faces input p r u i q h = j q (input p r u i q h)

    restrictInput : {U V W : S.Region} (j : (p : Cell) → U p → V p)
      (pair : P.TotalProgram1 V W) (inclusion : (p : Cell) → V p → W p) (faces : Selection V) →
      Input V W pair inclusion faces →
      Input U W (P.restrictTotal1 j pair) (λ p u → inclusion p (j p u))
        (λ p u → faces p (j p u))
    restrictInput j pair inclusion faces input p r u = input p r (S.mapCertificate j u)

    reader : (U V : S.Region) (pair : P.TotalProgram1 U V) → Selection U →
      NormalizedMap (S.const9 V {X = X}) (S.const1 U {X = X})
    reader U V pair faces = strictPrecomposeNormalized (S.const9 V {X = X})
      (E.makeEnv1 U V pair) (S.const1 U {X = X}) (native U faces)

    restriction : (U V : S.Region) → ((p : Cell) → U p → V p) →
      NormalizedMap (S.const9 V {X = X}) (S.const1 U {X = X})
    restriction U V inclusion = (λ s → S.res1 inclusion {X = X} (drop s)) , (λ x → refl)

    readback : (U V : S.Region) (pair : P.TotalProgram1 U V)
      (inclusion : (p : Cell) → U p → V p) (faces : Selection U) →
      Input U V pair inclusion faces → reader U V pair faces ≡ restriction U V inclusion
    readback U V pair inclusion faces input i =
      (λ s → S.cochain1 tt* (λ p r u → S.layer1 (drop s) p r (input p r u i))) , (λ x → refl)

    mapReadback : {U V W : S.Region} (j : (p : Cell) → V p → W p)
      (pair : P.TotalProgram1 U V) (inclusion : (p : Cell) → U p → V p) (faces : Selection U)
      (input : Input U V pair inclusion faces) →
      cong (strictPrecomposeNormalized (S.const9 W {X = X}) (S.res9 j {X = X})
        (S.const1 U {X = X})) (readback U V pair inclusion faces input)
      ≡ readback U W (P.mapTotal1 j pair) (λ p u → j p (inclusion p u)) faces
          (mapInput j pair inclusion faces input)
    mapReadback j pair inclusion faces input = refl

    sourceReadback : {U V W : S.Region} (j : (p : Cell) → U p → V p)
      (pair : P.TotalProgram1 V W) (inclusion : (p : Cell) → V p → W p) (faces : Selection V)
      (input : Input V W pair inclusion faces) →
      cong (postcomposeNormalized (S.const9 W {X = X}) (S.const1 V {X = X})
        (S.res1 j {X = X})) (readback V W pair inclusion faces input)
      ≡ readback U W (P.restrictTotal1 j pair) (λ p u → inclusion p (j p u))
          (λ p u → faces p (j p u)) (restrictInput j pair inclusion faces input)
    sourceReadback j pair inclusion faces input = refl

    nativeSource : {U V : S.Region} (j : (p : Cell) → U p → V p) (faces : Selection V) →
      postcomposeNormalized (E.constEnv1 V) (S.const1 V {X = X}) (S.res1 j {X = X}) (native V faces)
      ≡ strictPrecomposeNormalized (E.constEnv1 V) (E.restrictEnv1 j)
          (S.const1 U {X = X}) (native U (λ p u → faces p (j p u)))
    nativeSource j faces = refl

    comparisonSource : (m : C.Model1) {U V : S.Region}
      (j : (p : Cell) → U p → V p) (faces : Selection V) →
      cong (postcomposeNormalized (E.constEnv1 V) (S.const1 V {X = X}) (S.res1 j {X = X}))
        (comparison m V faces)
      ≡ cong (strictPrecomposeNormalized (E.constEnv1 V) (E.restrictEnv1 j)
          (S.const1 U {X = X})) (comparison m U (λ p u → faces p (j p u)))
    comparisonSource m j faces = refl
