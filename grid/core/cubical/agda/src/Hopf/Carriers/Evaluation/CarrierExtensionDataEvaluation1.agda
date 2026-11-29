{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation1 where

-- Actual reading from carrier-section environments. The local operators
-- are complete normalized cells and are chosen only over solid carriers.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized; naturalThroughEnvironment)
open import Hopf.Foundations.NormalizedCellLeftUnit using (prependReflexivity)
open import Hopf.Foundations.NormalizedSourceComposition
open import Hopf.Foundations.NormalizedAssociativity
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Carriers.Induction.CarrierExtensionData1 as Environments
import Hopf.Cochains.BoundedCochains as Core

module Construction {ℓ : Level}
  (C D : Type ℓ)
  (pr le : C → C → Type ℓ)
  (weak : {p q : C} → pr p q → le p q)
  (rank : C → ℕ) (ident : (p : C) → le p p)
  (tf tl : D → D → Type ℓ)
  (tw : {p q : D} → tf p q → tl p q) (dim : D → ℕ)
  (T : C → D → Type ℓ)
  (propT : (p : C) (d : D) → isProp (T p d))
  (inside : (q p : C) → pr q p → (d : D) → T q d → T p d)
  (X : Type ℓ) where

  module E = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain0; const0; res0; Cochain1; const1; res1; cochain1; lower1)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    unit : (p : C) → X ≃ Sec (T p)
    unit p = Target.const9 (T p) {X = X} , solid p

    localBoundary0 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (S.const0 (S.Below p) {X = X})
    localBoundary0 p = (λ _ → tt*) , (λ _ → refl)

    Choices0 : C → Type ℓ
    Choices0 p = Op.Operators (Target.const9 (T p) {X = X})
      (S.const0 (S.Below p) {X = X}) (localBoundary0 p)

    Model1 : Type ℓ
    Model1 = (p : C) → rank p ≡ 0 → Choices0 p

    abstract
      unique1 : isContr Model1
      unique1 = isContrΠ λ p → isContrΠ λ r →
        Op.Solid.operatorsContractible (unit p) (S.const0 (S.Below p) {X = X}) (localBoundary0 p)

    readEnv1 : Model1 → (U : S.Region) → E.Env1 U → S.Cochain1 U X
    readEnv1 m U e = S.cochain1 tt* λ p r u → fst (m p r) (E.at1 e p (u p (ident p)))

    keepEnv1 : (m : Model1) (U : S.Region) (x : X) →
      S.const1 U {X = X} x ≡ readEnv1 m U (E.constEnv1 U x)
    keepEnv1 m U x i = S.cochain1 tt* λ p r u → snd (m p r) x i

    readEnvPair1 : Model1 → (U : S.Region) →
      NormalizedMap (E.constEnv1 U) (S.const1 U {X = X})
    readEnvPair1 m U = readEnv1 m U , keepEnv1 m U

    abstract
      sourceEnv1 : (m : Model1) {U V : S.Region} (j : E.P.Include U V) (e : E.Env1 V) →
        S.res1 j {X = X} (readEnv1 m V e) ≡ readEnv1 m U (E.restrictEnv1 j e)
      sourceEnv1 m j e = refl
