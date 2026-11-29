{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation2 where

-- Stage 2. The preceding local fields are in a separate module, so
-- their checked abstract boundaries remain closed in this stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized; naturalThroughEnvironment)
open import Hopf.Foundations.NormalizedCellLeftUnit using (prependReflexivity)
open import Hopf.Foundations.NormalizedSourceComposition
open import Hopf.Foundations.NormalizedAssociativity
import Hopf.Foundations.NormalizedCellOperators as Op
import Hopf.Foundations.NormalizedLocalDomain as Domains
import Hopf.Homotopy.CellOperatorNormalization as Normalization
import Hopf.Foundations.NormalizedSourceComparison as SourceComparison
import Hopf.Foundations.NormalizedAmbientComparison as AmbientComparison
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation1 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData2 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain1; const1; res1; Cochain2; const2; res2; cochain2; lower2)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0)
    open Prior public

    localEnvironmentPair1 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv1 (S.Below p))
    localEnvironmentPair1 p = E.makePair1 (S.Below p) (T p)
      (E.P.canonicalTotal1 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain1 (p : C) = Domains.Construction (unit p)
      (E.constEnv1 (S.Below p)) (localEnvironmentPair1 p)

    localBoundary1 : (m : Model1) (p : C) →
      NormalizedMap (LocalDomain1.unit p) (S.const1 (S.Below p) {X = X})
    localBoundary1 m p = LocalDomain1.boundary p
      (S.const1 (S.Below p) {X = X}) (readEnvPair1 m (S.Below p))

    Choices1 : Model1 → C → Type ℓ
    Choices1 m p = Op.Operators (LocalDomain1.unit p)
      (S.const1 (S.Below p) {X = X}) (localBoundary1 m p)

    Model2 : Type ℓ
    Model2 = Σ Model1 (λ m → (p : C) → rank p ≡ 1 → Choices1 m p)

    model2 : (m : Model1) → ((p : C) → rank p ≡ 1 → Choices1 m p) → Model2
    model2 m choice = m , choice
    previous2 : Model2 → Model1
    previous2 = fst
    choose2 : (m : Model2) → (p : C) → rank p ≡ 1 → Choices1 (previous2 m) p
    choose2 = snd

    modelView2 : Iso Model2
      (Σ Model1 (λ m → (p : C) → rank p ≡ 1 → Choices1 m p))
    modelView2 .Iso.fun m = previous2 m , choose2 m
    modelView2 .Iso.inv m = model2 (fst m) (snd m)
    modelView2 .Iso.sec m = refl
    modelView2 .Iso.ret m = refl

    abstract
      unique2 : isContr Model2
      unique2 = isOfHLevelRetractFromIso 0 modelView2
        (isContrΣ unique1 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain1.equivalence p)
            (S.const1 (S.Below p) {X = X}) (localBoundary1 m p))

    localField2 : (m : Model2) (p : C) (r : rank p ≡ 1)
      (boundary : E.Env1 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv1 p s) →
      Σ X (λ y → readEnv1 (previous2 m) (S.Below p) boundary
        ≡ S.const1 (S.Below p) {X = X} y)
    localField2 m p r boundary s path = fst (choose2 m p r) (s , boundary , path)

    localPoint2 : (m : Model2) (p : C) (r : rank p ≡ 1)
      (boundary : E.Env1 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv1 p s) →
      fst (localField2 m p r boundary s path) ≡ fst (fst (choose2 m p r) (s , boundary , path))
    localPoint2 m p r boundary s path = refl

    module CellNormalization2 (m : Model2) (p : C) (r : rank p ≡ 1) =
      Normalization.Construction (LocalDomain1.unit p)
        (S.const1 (S.Below p) {X = X}) (localBoundary1 (previous2 m) p)
        (choose2 m p r)

    keepCell2 : (m : Model2) (p : C) (r : rank p ≡ 1) (x : X) →
      CellNormalization2.Normal m p r x
    keepCell2 m p r x = CellNormalization2.normal m p r x

    readEnv2 : Model2 → (U : S.Region) → E.Env2 U → S.Cochain2 U X
    readEnv2 m U e = S.cochain2 (readEnv1 (previous2 m) U (E.lowerEnv2 e))
      λ p r u → localField2 m p r
        (E.restrictEnv1 (S.includeFaces u) (E.lowerEnv2 e))
        (E.at2 e p (u p (ident p))) (E.pathEnv2 e p r u)

    keepEnv2 : (m : Model2) (U : S.Region) (x : X) →
      S.const2 U {X = X} x ≡ readEnv2 m U (E.constEnv2 U x)
    keepEnv2 m U x i = S.cochain2 (keepEnv1 (previous2 m) U x i)
      λ p r u → keepCell2 m p r x i

    readEnvPair2 : Model2 → (U : S.Region) →
      NormalizedMap (E.constEnv2 U) (S.const2 U {X = X})
    readEnvPair2 m U = readEnv2 m U , keepEnv2 m U

    sourceEnv2 : (m : Model2) {U V : S.Region} (j : E.P.Include U V) (e : E.Env2 V) →
      S.res2 j {X = X} (readEnv2 m V e) ≡ readEnv2 m U (E.restrictEnv2 j e)
    sourceEnv2 m j e = refl

    readPair2 : Model2 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const2 U {X = X})
    readPair2 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv2 U) (S.const2 U {X = X})
      (E.canonicalPair2 U V propV image) (readEnvPair2 m U)

    read2 : Model2 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain2 U X
    read2 m U V propV image = fst (readPair2 m U V propV image)

    keep2 : (m : Model2) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const2 U {X = X} x ≡ read2 m U V propV image (Target.const9 V {X = X} x)
    keep2 m U V propV image = snd (readPair2 m U V propV image)

    module AmbientComparison2 (m : Model2) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv2 U) (S.const2 U {X = X})
        (E.canonicalPair2 U V propV image)
        (E.canonicalPair2 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient2 U {V = V} {W = W} propV propW j image)
        (readEnvPair2 m U)
    open AmbientComparison2 public using () renaming (comparison to ambientPair2)

    sourceEnvPair2 : (m : Model2) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv2 V) (S.const2 V {X = X})
        (S.res2 j {X = X}) (readEnvPair2 m V)
      ≡ strictPrecomposeNormalized (E.constEnv2 V) (E.restrictEnv2 j)
        (S.const2 U {X = X}) (readEnvPair2 m U)
    sourceEnvPair2 m j = refl

    sourceEnvComposition2 : (m : Model2) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv2 V) (S.const2 V {X = X})
        (S.res2 {U = U} {V = V} j {X = X}) (readEnvPair2 m V)
      ≡ composeNormalized (E.constEnv2 V) (E.constEnv2 U) (S.const2 U {X = X})
          (E.restrictPair2 {U = U} {V = V} j) (readEnvPair2 m U)
    sourceEnvComposition2 m {U = U} {V = V} j i =
      (λ e → readEnv2 m U (E.restrictEnv2 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv2 m U x) i)

    module SourceComparison2 (m : Model2) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env2 V} {U = E.Env2 U}
        {B = S.Cochain2 V X} {D = S.Cochain2 U X}
        (Target.const9 W {X = X})
        (E.constEnv2 V) (E.constEnv2 U) (S.const2 V {X = X})
        (S.res2 {U = U} {V = V} j {X = X})
        (E.canonicalPair2 V W propW image)
        (E.canonicalPair2 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair2 {U = U} {V = V} j)
        (E.canonicalSource2 {U = U} {V = V} j W propW image)
        (readEnvPair2 m V) (readEnvPair2 m U)
        (sourceEnvComposition2 m {U = U} {V = V} j)
    open SourceComparison2 public using ()
      renaming (comparison to sourcePair2; value to source2)

