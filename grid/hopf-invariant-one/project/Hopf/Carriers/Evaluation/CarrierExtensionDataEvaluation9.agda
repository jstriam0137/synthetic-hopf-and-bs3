{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation9 where

-- Stage 9. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation8 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData9 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain8; const8; res8; Cochain9; const9; res9; cochain9; lower9)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3; Model4; unique4; readEnv4; keepEnv4; readEnvPair4; sourceEnv4; localBoundary3; Choices3; model4; previous4; choose4; modelView4; localField4; localPoint4; keepCell4; readPair4; read4; keep4; ambientPair4; source4; sourceEnvPair4; sourcePair4; readerPrefix4; prefixEnvPair4; prefixPair4; Model5; unique5; readEnv5; keepEnv5; readEnvPair5; sourceEnv5; localBoundary4; Choices4; model5; previous5; choose5; modelView5; localField5; localPoint5; keepCell5; readPair5; read5; keep5; ambientPair5; source5; sourceEnvPair5; sourcePair5; readerPrefix5; prefixEnvPair5; prefixPair5; Model6; unique6; readEnv6; keepEnv6; readEnvPair6; sourceEnv6; localBoundary5; Choices5; model6; previous6; choose6; modelView6; localField6; localPoint6; keepCell6; readPair6; read6; keep6; ambientPair6; source6; sourceEnvPair6; sourcePair6; readerPrefix6; prefixEnvPair6; prefixPair6; Model7; unique7; readEnv7; keepEnv7; readEnvPair7; sourceEnv7; localBoundary6; Choices6; model7; previous7; choose7; modelView7; localField7; localPoint7; keepCell7; readPair7; read7; keep7; ambientPair7; source7; sourceEnvPair7; sourcePair7; readerPrefix7; prefixEnvPair7; prefixPair7; Model8; unique8; readEnv8; keepEnv8; readEnvPair8; sourceEnv8; localBoundary7; Choices7; model8; previous8; choose8; modelView8; localField8; localPoint8; keepCell8; readPair8; read8; keep8; ambientPair8; source8; sourceEnvPair8; sourcePair8; readerPrefix8; prefixEnvPair8; prefixPair8)
    open Prior public

    localEnvironmentPair8 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv8 (S.Below p))
    localEnvironmentPair8 p = E.makePair8 (S.Below p) (T p)
      (E.P.canonicalTotal8 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain8 (p : C) = Domains.Construction (unit p)
      (E.constEnv8 (S.Below p)) (localEnvironmentPair8 p)

    localBoundary8 : (m : Model8) (p : C) →
      NormalizedMap (LocalDomain8.unit p) (S.const8 (S.Below p) {X = X})
    localBoundary8 m p = LocalDomain8.boundary p
      (S.const8 (S.Below p) {X = X}) (readEnvPair8 m (S.Below p))

    Choices8 : Model8 → C → Type ℓ
    Choices8 m p = Op.Operators (LocalDomain8.unit p)
      (S.const8 (S.Below p) {X = X}) (localBoundary8 m p)

    Model9 : Type ℓ
    Model9 = Σ Model8 (λ m → (p : C) → rank p ≡ 8 → Choices8 m p)

    model9 : (m : Model8) → ((p : C) → rank p ≡ 8 → Choices8 m p) → Model9
    model9 m choice = m , choice
    previous9 : Model9 → Model8
    previous9 = fst
    choose9 : (m : Model9) → (p : C) → rank p ≡ 8 → Choices8 (previous9 m) p
    choose9 = snd

    modelView9 : Iso Model9
      (Σ Model8 (λ m → (p : C) → rank p ≡ 8 → Choices8 m p))
    modelView9 .Iso.fun m = previous9 m , choose9 m
    modelView9 .Iso.inv m = model9 (fst m) (snd m)
    modelView9 .Iso.sec m = refl
    modelView9 .Iso.ret m = refl

    abstract
      unique9 : isContr Model9
      unique9 = isOfHLevelRetractFromIso 0 modelView9
        (isContrΣ unique8 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain8.equivalence p)
            (S.const8 (S.Below p) {X = X}) (localBoundary8 m p))

    localField9 : (m : Model9) (p : C) (r : rank p ≡ 8)
      (boundary : E.Env8 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv8 p s) →
      Σ X (λ y → readEnv8 (previous9 m) (S.Below p) boundary
        ≡ S.const8 (S.Below p) {X = X} y)
    localField9 m p r boundary s path = fst (choose9 m p r) (s , boundary , path)

    localPoint9 : (m : Model9) (p : C) (r : rank p ≡ 8)
      (boundary : E.Env8 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv8 p s) →
      fst (localField9 m p r boundary s path) ≡ fst (fst (choose9 m p r) (s , boundary , path))
    localPoint9 m p r boundary s path = refl

    module CellNormalization9 (m : Model9) (p : C) (r : rank p ≡ 8) =
      Normalization.Construction (LocalDomain8.unit p)
        (S.const8 (S.Below p) {X = X}) (localBoundary8 (previous9 m) p)
        (choose9 m p r)

    keepCell9 : (m : Model9) (p : C) (r : rank p ≡ 8) (x : X) →
      CellNormalization9.Normal m p r x
    keepCell9 m p r x = CellNormalization9.normal m p r x

    readEnv9 : Model9 → (U : S.Region) → E.Env9 U → S.Cochain9 U X
    readEnv9 m U e = S.cochain9 (readEnv8 (previous9 m) U (E.lowerEnv9 e))
      λ p r u → localField9 m p r
        (E.restrictEnv8 (S.includeFaces u) (E.lowerEnv9 e))
        (E.at9 e p (u p (ident p))) (E.pathEnv9 e p r u)

    keepEnv9 : (m : Model9) (U : S.Region) (x : X) →
      S.const9 U {X = X} x ≡ readEnv9 m U (E.constEnv9 U x)
    keepEnv9 m U x i = S.cochain9 (keepEnv8 (previous9 m) U x i)
      λ p r u → keepCell9 m p r x i

    readEnvPair9 : Model9 → (U : S.Region) →
      NormalizedMap (E.constEnv9 U) (S.const9 U {X = X})
    readEnvPair9 m U = readEnv9 m U , keepEnv9 m U

    sourceEnv9 : (m : Model9) {U V : S.Region} (j : E.P.Include U V) (e : E.Env9 V) →
      S.res9 j {X = X} (readEnv9 m V e) ≡ readEnv9 m U (E.restrictEnv9 j e)
    sourceEnv9 m j e = refl

    readPair9 : Model9 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const9 U {X = X})
    readPair9 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv9 U) (S.const9 U {X = X})
      (E.canonicalPair9 U V propV image) (readEnvPair9 m U)

    read9 : Model9 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain9 U X
    read9 m U V propV image = fst (readPair9 m U V propV image)

    keep9 : (m : Model9) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const9 U {X = X} x ≡ read9 m U V propV image (Target.const9 V {X = X} x)
    keep9 m U V propV image = snd (readPair9 m U V propV image)

    module AmbientComparison9 (m : Model9) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv9 U) (S.const9 U {X = X})
        (E.canonicalPair9 U V propV image)
        (E.canonicalPair9 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient9 U {V = V} {W = W} propV propW j image)
        (readEnvPair9 m U)
    open AmbientComparison9 public using () renaming (comparison to ambientPair9)

    sourceEnvPair9 : (m : Model9) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv9 V) (S.const9 V {X = X})
        (S.res9 j {X = X}) (readEnvPair9 m V)
      ≡ strictPrecomposeNormalized (E.constEnv9 V) (E.restrictEnv9 j)
        (S.const9 U {X = X}) (readEnvPair9 m U)
    sourceEnvPair9 m j = refl

    sourceEnvComposition9 : (m : Model9) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv9 V) (S.const9 V {X = X})
        (S.res9 {U = U} {V = V} j {X = X}) (readEnvPair9 m V)
      ≡ composeNormalized (E.constEnv9 V) (E.constEnv9 U) (S.const9 U {X = X})
          (E.restrictPair9 {U = U} {V = V} j) (readEnvPair9 m U)
    sourceEnvComposition9 m {U = U} {V = V} j i =
      (λ e → readEnv9 m U (E.restrictEnv9 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv9 m U x) i)

    module SourceComparison9 (m : Model9) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env9 V} {U = E.Env9 U}
        {B = S.Cochain9 V X} {D = S.Cochain9 U X}
        (Target.const9 W {X = X})
        (E.constEnv9 V) (E.constEnv9 U) (S.const9 V {X = X})
        (S.res9 {U = U} {V = V} j {X = X})
        (E.canonicalPair9 V W propW image)
        (E.canonicalPair9 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair9 {U = U} {V = V} j)
        (E.canonicalSource9 {U = U} {V = V} j W propW image)
        (readEnvPair9 m V) (readEnvPair9 m U)
        (sourceEnvComposition9 m {U = U} {V = V} j)
    open SourceComparison9 public using ()
      renaming (comparison to sourcePair9; value to source9)

    readerPrefix9 : (m : Model9) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower9 (read9 m U V propV image s)
      ≡ read8 (previous9 m) U V propV image s
    readerPrefix9 m U V propV image s =
      cong (readEnv8 (previous9 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix9 U V propV image))

    prefixEnvPair9 : (m : Model9) (U : S.Region) →
      postcomposeNormalized (E.constEnv9 U) (S.const9 U {X = X})
        S.lower9 (readEnvPair9 m U)
      ≡ strictPrecomposeNormalized (E.constEnv9 U) E.lowerEnv9
        (S.const8 U {X = X}) (readEnvPair8 (previous9 m) U)
    prefixEnvPair9 m U = refl

    prefixPair9 : (m : Model9) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const9 U {X = X})
        S.lower9 (readPair9 m U V propV image)
      ≡ readPair8 (previous9 m) U V propV image
    prefixPair9 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv9 U) (S.const9 U {X = X}) E.lowerEnv9 S.lower9
        (E.canonicalPair9 U V propV image)
        (E.canonicalPair8 U V propV image)
        (E.canonicalPrefix9 U V propV image)
        (readEnvPair9 m U) (readEnvPair8 (previous9 m) U) (prefixEnvPair9 m U)
