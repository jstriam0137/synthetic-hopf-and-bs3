{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierRefinementEvaluation1 where

-- The first reader layer is compatible with changing carriers. This is
-- an equality of normalized cochain maps, including their constant paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedPathAdjustment
import Hopf.Foundations.NormalizedCellOperators as Op
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Hopf.Foundations.NormalizedOperatorPrecomposition
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation1 as Reading
import Hopf.Carriers.Induction.CarrierRefinementExtensionData2 as Refinement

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

  module RT = Reading.Construction C D pr le weak rank ident tf tl tw dim T propT insideT X
  module RK = Reading.Construction C D pr le weak rank ident tf tl tw dim K propK insideK X
  module E = Refinement.Construction C D pr le weak rank ident tf tl tw dim
    T K propT propK insideT insideK j X
  module S = RT.S
  module Target = RT.Target

  module Solid
    (solidT : (p : C) → isEquiv (Target.const9 (T p) {X = X}))
    (solidK : (p : C) → isEquiv (Target.const9 (K p) {X = X})) where
    module Small = RT.Solid solidT
    module Large = RK.Solid solidK
    module Phi = E.Solid solidK

    promote1 : Small.Model1 → Large.Model1
    promote1 m p r = strictPrecomposeOperator
      (Target.const9 (K p) {X = X}) (Target.res9 (j p) {X = X})
      (S.const0 (S.Below p) {X = X}) (Small.localBoundary0 p) (m p r)

    readerComparison1 : (m : Small.Model1) (U : S.Region) →
      composeNormalized (RK.E.constEnv1 U) (RT.E.constEnv1 U)
        (S.const1 U {X = X}) (Phi.pair1 U) (Small.readEnvPair1 m U)
      ≡ Large.readEnvPair1 (promote1 m) U
    readerComparison1 m U i =
      Large.readEnv1 (promote1 m) U ,
      (λ x → rUnit (Small.keepEnv1 m U x) (~ i))

    abstract
      choicePath1 : (m : Small.Model1) (n : Large.Model1) (p : C)
        (r : rank p ≡ 0) → promote1 m p r ≡ n p r
      choicePath1 m n p r = isContr→isProp
        (Op.Solid.operatorsContractible (Large.unit p)
          (S.const0 (S.Below p) {X = X}) (Large.localBoundary0 p))
        (promote1 m p r) (n p r)

    strictCompare1 : (m : Small.Model1) (n : Large.Model1) (U : S.Region) →
      strictPrecomposeNormalized (RK.E.constEnv1 U) (Phi.refine1 U)
        (S.const1 U {X = X}) (Small.readEnvPair1 m U)
      ≡ Large.readEnvPair1 n U
    strictCompare1 m n U i =
      (λ e → S.cochain1 tt* (λ p r u →
        fst (choicePath1 m n p r i) (RK.E.at1 e p (u p (ident p))))) ,
      (λ x k → S.cochain1 tt* (λ p r u → snd (choicePath1 m n p r i) x k))

    compare1 : (m : Small.Model1) (n : Large.Model1) (U : S.Region) →
      composeNormalized (RK.E.constEnv1 U) (RT.E.constEnv1 U)
        (S.const1 U {X = X}) (Phi.pair1 U) (Small.readEnvPair1 m U)
      ≡ Large.readEnvPair1 n U
    compare1 m n U = adjustStart
      (λ k x → rUnit (Small.keepEnv1 m U x) (~ k))
      (strictCompare1 m n U)
