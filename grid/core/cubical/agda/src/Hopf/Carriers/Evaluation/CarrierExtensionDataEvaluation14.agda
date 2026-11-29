{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation14 where

-- Stage 14. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation13 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData14 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation13 as Presentation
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain13; const13; res13; Cochain14; const14; res14; cochain14; lower14)
  module Target = E.Target
  module LocalPresentation = Presentation.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair)
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3; Model4; unique4; readEnv4; keepEnv4; readEnvPair4; sourceEnv4; localBoundary3; Choices3; model4; previous4; choose4; modelView4; localField4; localPoint4; keepCell4; readPair4; read4; keep4; ambientPair4; source4; sourceEnvPair4; sourcePair4; readerPrefix4; prefixEnvPair4; prefixPair4; Model5; unique5; readEnv5; keepEnv5; readEnvPair5; sourceEnv5; localBoundary4; Choices4; model5; previous5; choose5; modelView5; localField5; localPoint5; keepCell5; readPair5; read5; keep5; ambientPair5; source5; sourceEnvPair5; sourcePair5; readerPrefix5; prefixEnvPair5; prefixPair5; Model6; unique6; readEnv6; keepEnv6; readEnvPair6; sourceEnv6; localBoundary5; Choices5; model6; previous6; choose6; modelView6; localField6; localPoint6; keepCell6; readPair6; read6; keep6; ambientPair6; source6; sourceEnvPair6; sourcePair6; readerPrefix6; prefixEnvPair6; prefixPair6; Model7; unique7; readEnv7; keepEnv7; readEnvPair7; sourceEnv7; localBoundary6; Choices6; model7; previous7; choose7; modelView7; localField7; localPoint7; keepCell7; readPair7; read7; keep7; ambientPair7; source7; sourceEnvPair7; sourcePair7; readerPrefix7; prefixEnvPair7; prefixPair7; Model8; unique8; readEnv8; keepEnv8; readEnvPair8; sourceEnv8; localBoundary7; Choices7; model8; previous8; choose8; modelView8; localField8; localPoint8; keepCell8; readPair8; read8; keep8; ambientPair8; source8; sourceEnvPair8; sourcePair8; readerPrefix8; prefixEnvPair8; prefixPair8; Model9; unique9; readEnv9; keepEnv9; readEnvPair9; sourceEnv9; localBoundary8; Choices8; model9; previous9; choose9; modelView9; localField9; localPoint9; keepCell9; readPair9; read9; keep9; ambientPair9; source9; sourceEnvPair9; sourcePair9; readerPrefix9; prefixEnvPair9; prefixPair9; Model10; unique10; readEnv10; keepEnv10; readEnvPair10; sourceEnv10; localBoundary9; Choices9; model10; previous10; choose10; modelView10; localField10; localPoint10; keepCell10; readPair10; read10; keep10; ambientPair10; source10; sourceEnvPair10; sourcePair10; readerPrefix10; prefixEnvPair10; prefixPair10; Model11; unique11; readEnv11; keepEnv11; readEnvPair11; sourceEnv11; localBoundary10; Choices10; model11; previous11; choose11; modelView11; localField11; localPoint11; keepCell11; readPair11; read11; keep11; ambientPair11; source11; sourceEnvPair11; sourcePair11; readerPrefix11; prefixEnvPair11; prefixPair11; Model12; unique12; readEnv12; keepEnv12; readEnvPair12; sourceEnv12; localBoundary11; Choices11; model12; previous12; choose12; modelView12; localField12; localPoint12; keepCell12; readPair12; read12; keep12; ambientPair12; source12; sourceEnvPair12; sourcePair12; readerPrefix12; prefixEnvPair12; prefixPair12; Model13; unique13; readEnv13; keepEnv13; readEnvPair13; sourceEnv13; localBoundary12; Choices12; model13; previous13; choose13; modelView13; localField13; localPoint13; keepCell13; readPair13; read13; keep13; ambientPair13; source13; sourceEnvPair13; sourcePair13; readerPrefix13; prefixEnvPair13; prefixPair13)
    open Prior public

    localEnvironmentPair13 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv13 (S.Below p))
    localEnvironmentPair13 p = LocalPresentation.leftPair (S.Below p) (T p)
      (E.P.canonicalTotal13 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain13 (p : C) = Domains.Construction (unit p)
      (E.constEnv13 (S.Below p)) (localEnvironmentPair13 p)

    localBoundary13 : (m : Model13) (p : C) →
      NormalizedMap (LocalDomain13.unit p) (S.const13 (S.Below p) {X = X})
    localBoundary13 m p = LocalDomain13.boundary p
      (S.const13 (S.Below p) {X = X}) (readEnvPair13 m (S.Below p))

    Choices13 : Model13 → C → Type ℓ
    Choices13 m p = Op.Operators (LocalDomain13.unit p)
      (S.const13 (S.Below p) {X = X}) (localBoundary13 m p)

    Model14 : Type ℓ
    Model14 = Σ Model13 (λ m → (p : C) → rank p ≡ 13 → Choices13 m p)

    model14 : (m : Model13) → ((p : C) → rank p ≡ 13 → Choices13 m p) → Model14
    model14 m choice = m , choice
    previous14 : Model14 → Model13
    previous14 = fst
    choose14 : (m : Model14) → (p : C) → rank p ≡ 13 → Choices13 (previous14 m) p
    choose14 = snd

    modelView14 : Iso Model14
      (Σ Model13 (λ m → (p : C) → rank p ≡ 13 → Choices13 m p))
    modelView14 .Iso.fun m = previous14 m , choose14 m
    modelView14 .Iso.inv m = model14 (fst m) (snd m)
    modelView14 .Iso.sec m = refl
    modelView14 .Iso.ret m = refl

    abstract
      unique14 : isContr Model14
      unique14 = isOfHLevelRetractFromIso 0 modelView14
        (isContrΣ unique13 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain13.equivalence p)
            (S.const13 (S.Below p) {X = X}) (localBoundary13 m p))

    localField14 : (m : Model14) (p : C) (r : rank p ≡ 13)
      (boundary : E.Env13 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv13 p s) →
      Σ X (λ y → readEnv13 (previous14 m) (S.Below p) boundary
        ≡ S.const13 (S.Below p) {X = X} y)
    localField14 m p r boundary s path = fst (choose14 m p r) (s , boundary , path)

    localPoint14 : (m : Model14) (p : C) (r : rank p ≡ 13)
      (boundary : E.Env13 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv13 p s) →
      fst (localField14 m p r boundary s path) ≡ fst (fst (choose14 m p r) (s , boundary , path))
    localPoint14 m p r boundary s path = refl

    module CellNormalization14 (m : Model14) (p : C) (r : rank p ≡ 13) =
      Normalization.Construction (LocalDomain13.unit p)
        (S.const13 (S.Below p) {X = X}) (localBoundary13 (previous14 m) p)
        (choose14 m p r)

    keepCell14 : (m : Model14) (p : C) (r : rank p ≡ 13) (x : X) →
      CellNormalization14.Normal m p r x
    keepCell14 m p r x = CellNormalization14.normal m p r x

    readEnv14 : Model14 → (U : S.Region) → E.Env14 U → S.Cochain14 U X
    readEnv14 m U e = S.cochain14 (readEnv13 (previous14 m) U (E.lowerEnv14 e))
      λ p r u → localField14 m p r
        (E.restrictEnv13 (S.includeFaces u) (E.lowerEnv14 e))
        (E.at14 e p (u p (ident p))) (E.pathEnv14 e p r u)

    keepEnv14 : (m : Model14) (U : S.Region) (x : X) →
      S.const14 U {X = X} x ≡ readEnv14 m U (E.constEnv14 U x)
    keepEnv14 m U x i = S.cochain14 (keepEnv13 (previous14 m) U x i)
      λ p r u → keepCell14 m p r x i

    readEnvPair14 : Model14 → (U : S.Region) →
      NormalizedMap (E.constEnv14 U) (S.const14 U {X = X})
    readEnvPair14 m U = readEnv14 m U , keepEnv14 m U

    sourceEnv14 : (m : Model14) {U V : S.Region} (j : E.P.Include U V) (e : E.Env14 V) →
      S.res14 j {X = X} (readEnv14 m V e) ≡ readEnv14 m U (E.restrictEnv14 j e)
    sourceEnv14 m j e = refl

    readPair14 : Model14 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const14 U {X = X})
    readPair14 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv14 U) (S.const14 U {X = X})
      (E.canonicalPair14 U V propV image) (readEnvPair14 m U)

    read14 : Model14 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain14 U X
    read14 m U V propV image = fst (readPair14 m U V propV image)

    keep14 : (m : Model14) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const14 U {X = X} x ≡ read14 m U V propV image (Target.const9 V {X = X} x)
    keep14 m U V propV image = snd (readPair14 m U V propV image)

    module AmbientComparison14 (m : Model14) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv14 U) (S.const14 U {X = X})
        (E.canonicalPair14 U V propV image)
        (E.canonicalPair14 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient14 U {V = V} {W = W} propV propW j image)
        (readEnvPair14 m U)
    open AmbientComparison14 public using () renaming (comparison to ambientPair14)

    sourceEnvPair14 : (m : Model14) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv14 V) (S.const14 V {X = X})
        (S.res14 j {X = X}) (readEnvPair14 m V)
      ≡ strictPrecomposeNormalized (E.constEnv14 V) (E.restrictEnv14 j)
        (S.const14 U {X = X}) (readEnvPair14 m U)
    sourceEnvPair14 m j = refl

    sourceEnvComposition14 : (m : Model14) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv14 V) (S.const14 V {X = X})
        (S.res14 {U = U} {V = V} j {X = X}) (readEnvPair14 m V)
      ≡ composeNormalized (E.constEnv14 V) (E.constEnv14 U) (S.const14 U {X = X})
          (E.restrictPair14 {U = U} {V = V} j) (readEnvPair14 m U)
    sourceEnvComposition14 m {U = U} {V = V} j i =
      (λ e → readEnv14 m U (E.restrictEnv14 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv14 m U x) i)

    module SourceComparison14 (m : Model14) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env14 V} {U = E.Env14 U}
        {B = S.Cochain14 V X} {D = S.Cochain14 U X}
        (Target.const9 W {X = X})
        (E.constEnv14 V) (E.constEnv14 U) (S.const14 V {X = X})
        (S.res14 {U = U} {V = V} j {X = X})
        (E.canonicalPair14 V W propW image)
        (E.canonicalPair14 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair14 {U = U} {V = V} j)
        (E.canonicalSource14 {U = U} {V = V} j W propW image)
        (readEnvPair14 m V) (readEnvPair14 m U)
        (sourceEnvComposition14 m {U = U} {V = V} j)
    open SourceComparison14 public using ()
      renaming (comparison to sourcePair14; value to source14)

    readerPrefix14 : (m : Model14) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower14 (read14 m U V propV image s)
      ≡ read13 (previous14 m) U V propV image s
    readerPrefix14 m U V propV image s =
      cong (readEnv13 (previous14 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix14 U V propV image))

    prefixEnvPair14 : (m : Model14) (U : S.Region) →
      postcomposeNormalized (E.constEnv14 U) (S.const14 U {X = X})
        S.lower14 (readEnvPair14 m U)
      ≡ strictPrecomposeNormalized (E.constEnv14 U) E.lowerEnv14
        (S.const13 U {X = X}) (readEnvPair13 (previous14 m) U)
    prefixEnvPair14 m U = refl

    prefixPair14 : (m : Model14) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const14 U {X = X})
        S.lower14 (readPair14 m U V propV image)
      ≡ readPair13 (previous14 m) U V propV image
    prefixPair14 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv14 U) (S.const14 U {X = X}) E.lowerEnv14 S.lower14
        (E.canonicalPair14 U V propV image)
        (E.canonicalPair13 U V propV image)
        (E.canonicalPrefix14 U V propV image)
        (readEnvPair14 m U) (readEnvPair13 (previous14 m) U) (prefixEnvPair14 m U)
