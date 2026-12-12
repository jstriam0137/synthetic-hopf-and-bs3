{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation3 where

-- Stage 3. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation2 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData3 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain2; const2; res2; Cochain3; const3; res3; cochain3; lower3)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2)
    open Prior public

    localEnvironmentPair2 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv2 (S.Below p))
    localEnvironmentPair2 p = E.makePair2 (S.Below p) (T p)
      (E.P.canonicalTotal2 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain2 (p : C) = Domains.Construction (unit p)
      (E.constEnv2 (S.Below p)) (localEnvironmentPair2 p)

    localBoundary2 : (m : Model2) (p : C) →
      NormalizedMap (LocalDomain2.unit p) (S.const2 (S.Below p) {X = X})
    localBoundary2 m p = LocalDomain2.boundary p
      (S.const2 (S.Below p) {X = X}) (readEnvPair2 m (S.Below p))

    Choices2 : Model2 → C → Type ℓ
    Choices2 m p = Op.Operators (LocalDomain2.unit p)
      (S.const2 (S.Below p) {X = X}) (localBoundary2 m p)

    Model3 : Type ℓ
    Model3 = Σ Model2 (λ m → (p : C) → rank p ≡ 2 → Choices2 m p)

    model3 : (m : Model2) → ((p : C) → rank p ≡ 2 → Choices2 m p) → Model3
    model3 m choice = m , choice
    previous3 : Model3 → Model2
    previous3 = fst
    choose3 : (m : Model3) → (p : C) → rank p ≡ 2 → Choices2 (previous3 m) p
    choose3 = snd

    modelView3 : Iso Model3
      (Σ Model2 (λ m → (p : C) → rank p ≡ 2 → Choices2 m p))
    modelView3 .Iso.fun m = previous3 m , choose3 m
    modelView3 .Iso.inv m = model3 (fst m) (snd m)
    modelView3 .Iso.sec m = refl
    modelView3 .Iso.ret m = refl

    abstract
      unique3 : isContr Model3
      unique3 = isOfHLevelRetractFromIso 0 modelView3
        (isContrΣ unique2 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain2.equivalence p)
            (S.const2 (S.Below p) {X = X}) (localBoundary2 m p))

    localField3 : (m : Model3) (p : C) (r : rank p ≡ 2)
      (boundary : E.Env2 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv2 p s) →
      Σ X (λ y → readEnv2 (previous3 m) (S.Below p) boundary
        ≡ S.const2 (S.Below p) {X = X} y)
    localField3 m p r boundary s path = fst (choose3 m p r) (s , boundary , path)

    localPoint3 : (m : Model3) (p : C) (r : rank p ≡ 2)
      (boundary : E.Env2 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv2 p s) →
      fst (localField3 m p r boundary s path) ≡ fst (fst (choose3 m p r) (s , boundary , path))
    localPoint3 m p r boundary s path = refl

    module CellNormalization3 (m : Model3) (p : C) (r : rank p ≡ 2) =
      Normalization.Construction (LocalDomain2.unit p)
        (S.const2 (S.Below p) {X = X}) (localBoundary2 (previous3 m) p)
        (choose3 m p r)

    keepCell3 : (m : Model3) (p : C) (r : rank p ≡ 2) (x : X) →
      CellNormalization3.Normal m p r x
    keepCell3 m p r x = CellNormalization3.normal m p r x

    readEnv3 : Model3 → (U : S.Region) → E.Env3 U → S.Cochain3 U X
    readEnv3 m U e = S.cochain3 (readEnv2 (previous3 m) U (E.lowerEnv3 e))
      λ p r u → localField3 m p r
        (E.restrictEnv2 (S.includeFaces u) (E.lowerEnv3 e))
        (E.at3 e p (u p (ident p))) (E.pathEnv3 e p r u)

    keepEnv3 : (m : Model3) (U : S.Region) (x : X) →
      S.const3 U {X = X} x ≡ readEnv3 m U (E.constEnv3 U x)
    keepEnv3 m U x i = S.cochain3 (keepEnv2 (previous3 m) U x i)
      λ p r u → keepCell3 m p r x i

    readEnvPair3 : Model3 → (U : S.Region) →
      NormalizedMap (E.constEnv3 U) (S.const3 U {X = X})
    readEnvPair3 m U = readEnv3 m U , keepEnv3 m U

    sourceEnv3 : (m : Model3) {U V : S.Region} (j : E.P.Include U V) (e : E.Env3 V) →
      S.res3 j {X = X} (readEnv3 m V e) ≡ readEnv3 m U (E.restrictEnv3 j e)
    sourceEnv3 m j e = refl

    readPair3 : Model3 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const3 U {X = X})
    readPair3 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv3 U) (S.const3 U {X = X})
      (E.canonicalPair3 U V propV image) (readEnvPair3 m U)

    read3 : Model3 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain3 U X
    read3 m U V propV image = fst (readPair3 m U V propV image)

    keep3 : (m : Model3) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const3 U {X = X} x ≡ read3 m U V propV image (Target.const9 V {X = X} x)
    keep3 m U V propV image = snd (readPair3 m U V propV image)

    module AmbientComparison3 (m : Model3) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv3 U) (S.const3 U {X = X})
        (E.canonicalPair3 U V propV image)
        (E.canonicalPair3 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient3 U {V = V} {W = W} propV propW j image)
        (readEnvPair3 m U)
    open AmbientComparison3 public using () renaming (comparison to ambientPair3)

    sourceEnvPair3 : (m : Model3) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv3 V) (S.const3 V {X = X})
        (S.res3 j {X = X}) (readEnvPair3 m V)
      ≡ strictPrecomposeNormalized (E.constEnv3 V) (E.restrictEnv3 j)
        (S.const3 U {X = X}) (readEnvPair3 m U)
    sourceEnvPair3 m j = refl

    sourceEnvComposition3 : (m : Model3) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv3 V) (S.const3 V {X = X})
        (S.res3 {U = U} {V = V} j {X = X}) (readEnvPair3 m V)
      ≡ composeNormalized (E.constEnv3 V) (E.constEnv3 U) (S.const3 U {X = X})
          (E.restrictPair3 {U = U} {V = V} j) (readEnvPair3 m U)
    sourceEnvComposition3 m {U = U} {V = V} j i =
      (λ e → readEnv3 m U (E.restrictEnv3 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv3 m U x) i)

    module SourceComparison3 (m : Model3) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env3 V} {U = E.Env3 U}
        {B = S.Cochain3 V X} {D = S.Cochain3 U X}
        (Target.const9 W {X = X})
        (E.constEnv3 V) (E.constEnv3 U) (S.const3 V {X = X})
        (S.res3 {U = U} {V = V} j {X = X})
        (E.canonicalPair3 V W propW image)
        (E.canonicalPair3 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair3 {U = U} {V = V} j)
        (E.canonicalSource3 {U = U} {V = V} j W propW image)
        (readEnvPair3 m V) (readEnvPair3 m U)
        (sourceEnvComposition3 m {U = U} {V = V} j)
    open SourceComparison3 public using ()
      renaming (comparison to sourcePair3; value to source3)

    readerPrefix3 : (m : Model3) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower3 (read3 m U V propV image s)
      ≡ read2 (previous3 m) U V propV image s
    readerPrefix3 m U V propV image s =
      cong (readEnv2 (previous3 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix3 U V propV image))

    prefixEnvPair3 : (m : Model3) (U : S.Region) →
      postcomposeNormalized (E.constEnv3 U) (S.const3 U {X = X})
        S.lower3 (readEnvPair3 m U)
      ≡ strictPrecomposeNormalized (E.constEnv3 U) E.lowerEnv3
        (S.const2 U {X = X}) (readEnvPair2 (previous3 m) U)
    prefixEnvPair3 m U = refl

    prefixPair3 : (m : Model3) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const3 U {X = X})
        S.lower3 (readPair3 m U V propV image)
      ≡ readPair2 (previous3 m) U V propV image
    prefixPair3 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv3 U) (S.const3 U {X = X}) E.lowerEnv3 S.lower3
        (E.canonicalPair3 U V propV image)
        (E.canonicalPair2 U V propV image)
        (E.canonicalPrefix3 U V propV image)
        (readEnvPair3 m U) (readEnvPair2 (previous3 m) U) (prefixEnvPair3 m U)
