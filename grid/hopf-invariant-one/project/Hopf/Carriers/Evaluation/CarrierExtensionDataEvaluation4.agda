{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation4 where

-- Stage 4. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation3 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData4 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain3; const3; res3; Cochain4; const4; res4; cochain4; lower4)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3)
    open Prior public

    localEnvironmentPair3 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv3 (S.Below p))
    localEnvironmentPair3 p = E.makePair3 (S.Below p) (T p)
      (E.P.canonicalTotal3 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain3 (p : C) = Domains.Construction (unit p)
      (E.constEnv3 (S.Below p)) (localEnvironmentPair3 p)

    localBoundary3 : (m : Model3) (p : C) →
      NormalizedMap (LocalDomain3.unit p) (S.const3 (S.Below p) {X = X})
    localBoundary3 m p = LocalDomain3.boundary p
      (S.const3 (S.Below p) {X = X}) (readEnvPair3 m (S.Below p))

    Choices3 : Model3 → C → Type ℓ
    Choices3 m p = Op.Operators (LocalDomain3.unit p)
      (S.const3 (S.Below p) {X = X}) (localBoundary3 m p)

    Model4 : Type ℓ
    Model4 = Σ Model3 (λ m → (p : C) → rank p ≡ 3 → Choices3 m p)

    model4 : (m : Model3) → ((p : C) → rank p ≡ 3 → Choices3 m p) → Model4
    model4 m choice = m , choice
    previous4 : Model4 → Model3
    previous4 = fst
    choose4 : (m : Model4) → (p : C) → rank p ≡ 3 → Choices3 (previous4 m) p
    choose4 = snd

    modelView4 : Iso Model4
      (Σ Model3 (λ m → (p : C) → rank p ≡ 3 → Choices3 m p))
    modelView4 .Iso.fun m = previous4 m , choose4 m
    modelView4 .Iso.inv m = model4 (fst m) (snd m)
    modelView4 .Iso.sec m = refl
    modelView4 .Iso.ret m = refl

    abstract
      unique4 : isContr Model4
      unique4 = isOfHLevelRetractFromIso 0 modelView4
        (isContrΣ unique3 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain3.equivalence p)
            (S.const3 (S.Below p) {X = X}) (localBoundary3 m p))

    localField4 : (m : Model4) (p : C) (r : rank p ≡ 3)
      (boundary : E.Env3 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv3 p s) →
      Σ X (λ y → readEnv3 (previous4 m) (S.Below p) boundary
        ≡ S.const3 (S.Below p) {X = X} y)
    localField4 m p r boundary s path = fst (choose4 m p r) (s , boundary , path)

    localPoint4 : (m : Model4) (p : C) (r : rank p ≡ 3)
      (boundary : E.Env3 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv3 p s) →
      fst (localField4 m p r boundary s path) ≡ fst (fst (choose4 m p r) (s , boundary , path))
    localPoint4 m p r boundary s path = refl

    module CellNormalization4 (m : Model4) (p : C) (r : rank p ≡ 3) =
      Normalization.Construction (LocalDomain3.unit p)
        (S.const3 (S.Below p) {X = X}) (localBoundary3 (previous4 m) p)
        (choose4 m p r)

    keepCell4 : (m : Model4) (p : C) (r : rank p ≡ 3) (x : X) →
      CellNormalization4.Normal m p r x
    keepCell4 m p r x = CellNormalization4.normal m p r x

    readEnv4 : Model4 → (U : S.Region) → E.Env4 U → S.Cochain4 U X
    readEnv4 m U e = S.cochain4 (readEnv3 (previous4 m) U (E.lowerEnv4 e))
      λ p r u → localField4 m p r
        (E.restrictEnv3 (S.includeFaces u) (E.lowerEnv4 e))
        (E.at4 e p (u p (ident p))) (E.pathEnv4 e p r u)

    keepEnv4 : (m : Model4) (U : S.Region) (x : X) →
      S.const4 U {X = X} x ≡ readEnv4 m U (E.constEnv4 U x)
    keepEnv4 m U x i = S.cochain4 (keepEnv3 (previous4 m) U x i)
      λ p r u → keepCell4 m p r x i

    readEnvPair4 : Model4 → (U : S.Region) →
      NormalizedMap (E.constEnv4 U) (S.const4 U {X = X})
    readEnvPair4 m U = readEnv4 m U , keepEnv4 m U

    sourceEnv4 : (m : Model4) {U V : S.Region} (j : E.P.Include U V) (e : E.Env4 V) →
      S.res4 j {X = X} (readEnv4 m V e) ≡ readEnv4 m U (E.restrictEnv4 j e)
    sourceEnv4 m j e = refl

    readPair4 : Model4 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const4 U {X = X})
    readPair4 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv4 U) (S.const4 U {X = X})
      (E.canonicalPair4 U V propV image) (readEnvPair4 m U)

    read4 : Model4 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain4 U X
    read4 m U V propV image = fst (readPair4 m U V propV image)

    keep4 : (m : Model4) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const4 U {X = X} x ≡ read4 m U V propV image (Target.const9 V {X = X} x)
    keep4 m U V propV image = snd (readPair4 m U V propV image)

    module AmbientComparison4 (m : Model4) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv4 U) (S.const4 U {X = X})
        (E.canonicalPair4 U V propV image)
        (E.canonicalPair4 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient4 U {V = V} {W = W} propV propW j image)
        (readEnvPair4 m U)
    open AmbientComparison4 public using () renaming (comparison to ambientPair4)

    sourceEnvPair4 : (m : Model4) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv4 V) (S.const4 V {X = X})
        (S.res4 j {X = X}) (readEnvPair4 m V)
      ≡ strictPrecomposeNormalized (E.constEnv4 V) (E.restrictEnv4 j)
        (S.const4 U {X = X}) (readEnvPair4 m U)
    sourceEnvPair4 m j = refl

    sourceEnvComposition4 : (m : Model4) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv4 V) (S.const4 V {X = X})
        (S.res4 {U = U} {V = V} j {X = X}) (readEnvPair4 m V)
      ≡ composeNormalized (E.constEnv4 V) (E.constEnv4 U) (S.const4 U {X = X})
          (E.restrictPair4 {U = U} {V = V} j) (readEnvPair4 m U)
    sourceEnvComposition4 m {U = U} {V = V} j i =
      (λ e → readEnv4 m U (E.restrictEnv4 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv4 m U x) i)

    module SourceComparison4 (m : Model4) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env4 V} {U = E.Env4 U}
        {B = S.Cochain4 V X} {D = S.Cochain4 U X}
        (Target.const9 W {X = X})
        (E.constEnv4 V) (E.constEnv4 U) (S.const4 V {X = X})
        (S.res4 {U = U} {V = V} j {X = X})
        (E.canonicalPair4 V W propW image)
        (E.canonicalPair4 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair4 {U = U} {V = V} j)
        (E.canonicalSource4 {U = U} {V = V} j W propW image)
        (readEnvPair4 m V) (readEnvPair4 m U)
        (sourceEnvComposition4 m {U = U} {V = V} j)
    open SourceComparison4 public using ()
      renaming (comparison to sourcePair4; value to source4)

    readerPrefix4 : (m : Model4) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower4 (read4 m U V propV image s)
      ≡ read3 (previous4 m) U V propV image s
    readerPrefix4 m U V propV image s =
      cong (readEnv3 (previous4 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix4 U V propV image))

    prefixEnvPair4 : (m : Model4) (U : S.Region) →
      postcomposeNormalized (E.constEnv4 U) (S.const4 U {X = X})
        S.lower4 (readEnvPair4 m U)
      ≡ strictPrecomposeNormalized (E.constEnv4 U) E.lowerEnv4
        (S.const3 U {X = X}) (readEnvPair3 (previous4 m) U)
    prefixEnvPair4 m U = refl

    prefixPair4 : (m : Model4) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const4 U {X = X})
        S.lower4 (readPair4 m U V propV image)
      ≡ readPair3 (previous4 m) U V propV image
    prefixPair4 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv4 U) (S.const4 U {X = X}) E.lowerEnv4 S.lower4
        (E.canonicalPair4 U V propV image)
        (E.canonicalPair3 U V propV image)
        (E.canonicalPrefix4 U V propV image)
        (readEnvPair4 m U) (readEnvPair3 (previous4 m) U) (prefixEnvPair4 m U)
