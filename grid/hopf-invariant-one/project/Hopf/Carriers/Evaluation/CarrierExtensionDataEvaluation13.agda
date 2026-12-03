{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation13 where

-- Stage 13. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation12 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData13 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain12; const12; res12; Cochain13; const13; res13; cochain13; lower13)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3; Model4; unique4; readEnv4; keepEnv4; readEnvPair4; sourceEnv4; localBoundary3; Choices3; model4; previous4; choose4; modelView4; localField4; localPoint4; keepCell4; readPair4; read4; keep4; ambientPair4; source4; sourceEnvPair4; sourcePair4; readerPrefix4; prefixEnvPair4; prefixPair4; Model5; unique5; readEnv5; keepEnv5; readEnvPair5; sourceEnv5; localBoundary4; Choices4; model5; previous5; choose5; modelView5; localField5; localPoint5; keepCell5; readPair5; read5; keep5; ambientPair5; source5; sourceEnvPair5; sourcePair5; readerPrefix5; prefixEnvPair5; prefixPair5; Model6; unique6; readEnv6; keepEnv6; readEnvPair6; sourceEnv6; localBoundary5; Choices5; model6; previous6; choose6; modelView6; localField6; localPoint6; keepCell6; readPair6; read6; keep6; ambientPair6; source6; sourceEnvPair6; sourcePair6; readerPrefix6; prefixEnvPair6; prefixPair6; Model7; unique7; readEnv7; keepEnv7; readEnvPair7; sourceEnv7; localBoundary6; Choices6; model7; previous7; choose7; modelView7; localField7; localPoint7; keepCell7; readPair7; read7; keep7; ambientPair7; source7; sourceEnvPair7; sourcePair7; readerPrefix7; prefixEnvPair7; prefixPair7; Model8; unique8; readEnv8; keepEnv8; readEnvPair8; sourceEnv8; localBoundary7; Choices7; model8; previous8; choose8; modelView8; localField8; localPoint8; keepCell8; readPair8; read8; keep8; ambientPair8; source8; sourceEnvPair8; sourcePair8; readerPrefix8; prefixEnvPair8; prefixPair8; Model9; unique9; readEnv9; keepEnv9; readEnvPair9; sourceEnv9; localBoundary8; Choices8; model9; previous9; choose9; modelView9; localField9; localPoint9; keepCell9; readPair9; read9; keep9; ambientPair9; source9; sourceEnvPair9; sourcePair9; readerPrefix9; prefixEnvPair9; prefixPair9; Model10; unique10; readEnv10; keepEnv10; readEnvPair10; sourceEnv10; localBoundary9; Choices9; model10; previous10; choose10; modelView10; localField10; localPoint10; keepCell10; readPair10; read10; keep10; ambientPair10; source10; sourceEnvPair10; sourcePair10; readerPrefix10; prefixEnvPair10; prefixPair10; Model11; unique11; readEnv11; keepEnv11; readEnvPair11; sourceEnv11; localBoundary10; Choices10; model11; previous11; choose11; modelView11; localField11; localPoint11; keepCell11; readPair11; read11; keep11; ambientPair11; source11; sourceEnvPair11; sourcePair11; readerPrefix11; prefixEnvPair11; prefixPair11; Model12; unique12; readEnv12; keepEnv12; readEnvPair12; sourceEnv12; localBoundary11; Choices11; model12; previous12; choose12; modelView12; localField12; localPoint12; keepCell12; readPair12; read12; keep12; ambientPair12; source12; sourceEnvPair12; sourcePair12; readerPrefix12; prefixEnvPair12; prefixPair12)
    open Prior public

    localEnvironmentPair12 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv12 (S.Below p))
    localEnvironmentPair12 p = E.makePair12 (S.Below p) (T p)
      (E.P.canonicalTotal12 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain12 (p : C) = Domains.Construction (unit p)
      (E.constEnv12 (S.Below p)) (localEnvironmentPair12 p)

    localBoundary12 : (m : Model12) (p : C) →
      NormalizedMap (LocalDomain12.unit p) (S.const12 (S.Below p) {X = X})
    localBoundary12 m p = LocalDomain12.boundary p
      (S.const12 (S.Below p) {X = X}) (readEnvPair12 m (S.Below p))

    Choices12 : Model12 → C → Type ℓ
    Choices12 m p = Op.Operators (LocalDomain12.unit p)
      (S.const12 (S.Below p) {X = X}) (localBoundary12 m p)

    Model13 : Type ℓ
    Model13 = Σ Model12 (λ m → (p : C) → rank p ≡ 12 → Choices12 m p)

    model13 : (m : Model12) → ((p : C) → rank p ≡ 12 → Choices12 m p) → Model13
    model13 m choice = m , choice
    previous13 : Model13 → Model12
    previous13 = fst
    choose13 : (m : Model13) → (p : C) → rank p ≡ 12 → Choices12 (previous13 m) p
    choose13 = snd

    modelView13 : Iso Model13
      (Σ Model12 (λ m → (p : C) → rank p ≡ 12 → Choices12 m p))
    modelView13 .Iso.fun m = previous13 m , choose13 m
    modelView13 .Iso.inv m = model13 (fst m) (snd m)
    modelView13 .Iso.sec m = refl
    modelView13 .Iso.ret m = refl

    abstract
      unique13 : isContr Model13
      unique13 = isOfHLevelRetractFromIso 0 modelView13
        (isContrΣ unique12 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain12.equivalence p)
            (S.const12 (S.Below p) {X = X}) (localBoundary12 m p))

    localField13 : (m : Model13) (p : C) (r : rank p ≡ 12)
      (boundary : E.Env12 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv12 p s) →
      Σ X (λ y → readEnv12 (previous13 m) (S.Below p) boundary
        ≡ S.const12 (S.Below p) {X = X} y)
    localField13 m p r boundary s path = fst (choose13 m p r) (s , boundary , path)

    localPoint13 : (m : Model13) (p : C) (r : rank p ≡ 12)
      (boundary : E.Env12 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv12 p s) →
      fst (localField13 m p r boundary s path) ≡ fst (fst (choose13 m p r) (s , boundary , path))
    localPoint13 m p r boundary s path = refl

    module CellNormalization13 (m : Model13) (p : C) (r : rank p ≡ 12) =
      Normalization.Construction (LocalDomain12.unit p)
        (S.const12 (S.Below p) {X = X}) (localBoundary12 (previous13 m) p)
        (choose13 m p r)

    keepCell13 : (m : Model13) (p : C) (r : rank p ≡ 12) (x : X) →
      CellNormalization13.Normal m p r x
    keepCell13 m p r x = CellNormalization13.normal m p r x

    readEnv13 : Model13 → (U : S.Region) → E.Env13 U → S.Cochain13 U X
    readEnv13 m U e = S.cochain13 (readEnv12 (previous13 m) U (E.lowerEnv13 e))
      λ p r u → localField13 m p r
        (E.restrictEnv12 (S.includeFaces u) (E.lowerEnv13 e))
        (E.at13 e p (u p (ident p))) (E.pathEnv13 e p r u)

    keepEnv13 : (m : Model13) (U : S.Region) (x : X) →
      S.const13 U {X = X} x ≡ readEnv13 m U (E.constEnv13 U x)
    keepEnv13 m U x i = S.cochain13 (keepEnv12 (previous13 m) U x i)
      λ p r u → keepCell13 m p r x i

    readEnvPair13 : Model13 → (U : S.Region) →
      NormalizedMap (E.constEnv13 U) (S.const13 U {X = X})
    readEnvPair13 m U = readEnv13 m U , keepEnv13 m U

    sourceEnv13 : (m : Model13) {U V : S.Region} (j : E.P.Include U V) (e : E.Env13 V) →
      S.res13 j {X = X} (readEnv13 m V e) ≡ readEnv13 m U (E.restrictEnv13 j e)
    sourceEnv13 m j e = refl

    readPair13 : Model13 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const13 U {X = X})
    readPair13 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv13 U) (S.const13 U {X = X})
      (E.canonicalPair13 U V propV image) (readEnvPair13 m U)

    read13 : Model13 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain13 U X
    read13 m U V propV image = fst (readPair13 m U V propV image)

    keep13 : (m : Model13) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const13 U {X = X} x ≡ read13 m U V propV image (Target.const9 V {X = X} x)
    keep13 m U V propV image = snd (readPair13 m U V propV image)

    module AmbientComparison13 (m : Model13) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv13 U) (S.const13 U {X = X})
        (E.canonicalPair13 U V propV image)
        (E.canonicalPair13 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient13 U {V = V} {W = W} propV propW j image)
        (readEnvPair13 m U)
    open AmbientComparison13 public using () renaming (comparison to ambientPair13)

    sourceEnvPair13 : (m : Model13) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv13 V) (S.const13 V {X = X})
        (S.res13 j {X = X}) (readEnvPair13 m V)
      ≡ strictPrecomposeNormalized (E.constEnv13 V) (E.restrictEnv13 j)
        (S.const13 U {X = X}) (readEnvPair13 m U)
    sourceEnvPair13 m j = refl

    sourceEnvComposition13 : (m : Model13) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv13 V) (S.const13 V {X = X})
        (S.res13 {U = U} {V = V} j {X = X}) (readEnvPair13 m V)
      ≡ composeNormalized (E.constEnv13 V) (E.constEnv13 U) (S.const13 U {X = X})
          (E.restrictPair13 {U = U} {V = V} j) (readEnvPair13 m U)
    sourceEnvComposition13 m {U = U} {V = V} j i =
      (λ e → readEnv13 m U (E.restrictEnv13 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv13 m U x) i)

    module SourceComparison13 (m : Model13) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env13 V} {U = E.Env13 U}
        {B = S.Cochain13 V X} {D = S.Cochain13 U X}
        (Target.const9 W {X = X})
        (E.constEnv13 V) (E.constEnv13 U) (S.const13 V {X = X})
        (S.res13 {U = U} {V = V} j {X = X})
        (E.canonicalPair13 V W propW image)
        (E.canonicalPair13 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair13 {U = U} {V = V} j)
        (E.canonicalSource13 {U = U} {V = V} j W propW image)
        (readEnvPair13 m V) (readEnvPair13 m U)
        (sourceEnvComposition13 m {U = U} {V = V} j)
    open SourceComparison13 public using ()
      renaming (comparison to sourcePair13; value to source13)

    readerPrefix13 : (m : Model13) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower13 (read13 m U V propV image s)
      ≡ read12 (previous13 m) U V propV image s
    readerPrefix13 m U V propV image s =
      cong (readEnv12 (previous13 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix13 U V propV image))

    prefixEnvPair13 : (m : Model13) (U : S.Region) →
      postcomposeNormalized (E.constEnv13 U) (S.const13 U {X = X})
        S.lower13 (readEnvPair13 m U)
      ≡ strictPrecomposeNormalized (E.constEnv13 U) E.lowerEnv13
        (S.const12 U {X = X}) (readEnvPair12 (previous13 m) U)
    prefixEnvPair13 m U = refl

    prefixPair13 : (m : Model13) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const13 U {X = X})
        S.lower13 (readPair13 m U V propV image)
      ≡ readPair12 (previous13 m) U V propV image
    prefixPair13 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv13 U) (S.const13 U {X = X}) E.lowerEnv13 S.lower13
        (E.canonicalPair13 U V propV image)
        (E.canonicalPair12 U V propV image)
        (E.canonicalPrefix13 U V propV image)
        (readEnvPair13 m U) (readEnvPair12 (previous13 m) U) (prefixEnvPair13 m U)
