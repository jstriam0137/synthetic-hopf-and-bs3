{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation12 where

-- Stage 12. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation11 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData12 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain11; const11; res11; Cochain12; const12; res12; cochain12; lower12)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3; Model4; unique4; readEnv4; keepEnv4; readEnvPair4; sourceEnv4; localBoundary3; Choices3; model4; previous4; choose4; modelView4; localField4; localPoint4; keepCell4; readPair4; read4; keep4; ambientPair4; source4; sourceEnvPair4; sourcePair4; readerPrefix4; prefixEnvPair4; prefixPair4; Model5; unique5; readEnv5; keepEnv5; readEnvPair5; sourceEnv5; localBoundary4; Choices4; model5; previous5; choose5; modelView5; localField5; localPoint5; keepCell5; readPair5; read5; keep5; ambientPair5; source5; sourceEnvPair5; sourcePair5; readerPrefix5; prefixEnvPair5; prefixPair5; Model6; unique6; readEnv6; keepEnv6; readEnvPair6; sourceEnv6; localBoundary5; Choices5; model6; previous6; choose6; modelView6; localField6; localPoint6; keepCell6; readPair6; read6; keep6; ambientPair6; source6; sourceEnvPair6; sourcePair6; readerPrefix6; prefixEnvPair6; prefixPair6; Model7; unique7; readEnv7; keepEnv7; readEnvPair7; sourceEnv7; localBoundary6; Choices6; model7; previous7; choose7; modelView7; localField7; localPoint7; keepCell7; readPair7; read7; keep7; ambientPair7; source7; sourceEnvPair7; sourcePair7; readerPrefix7; prefixEnvPair7; prefixPair7; Model8; unique8; readEnv8; keepEnv8; readEnvPair8; sourceEnv8; localBoundary7; Choices7; model8; previous8; choose8; modelView8; localField8; localPoint8; keepCell8; readPair8; read8; keep8; ambientPair8; source8; sourceEnvPair8; sourcePair8; readerPrefix8; prefixEnvPair8; prefixPair8; Model9; unique9; readEnv9; keepEnv9; readEnvPair9; sourceEnv9; localBoundary8; Choices8; model9; previous9; choose9; modelView9; localField9; localPoint9; keepCell9; readPair9; read9; keep9; ambientPair9; source9; sourceEnvPair9; sourcePair9; readerPrefix9; prefixEnvPair9; prefixPair9; Model10; unique10; readEnv10; keepEnv10; readEnvPair10; sourceEnv10; localBoundary9; Choices9; model10; previous10; choose10; modelView10; localField10; localPoint10; keepCell10; readPair10; read10; keep10; ambientPair10; source10; sourceEnvPair10; sourcePair10; readerPrefix10; prefixEnvPair10; prefixPair10; Model11; unique11; readEnv11; keepEnv11; readEnvPair11; sourceEnv11; localBoundary10; Choices10; model11; previous11; choose11; modelView11; localField11; localPoint11; keepCell11; readPair11; read11; keep11; ambientPair11; source11; sourceEnvPair11; sourcePair11; readerPrefix11; prefixEnvPair11; prefixPair11)
    open Prior public

    localEnvironmentPair11 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv11 (S.Below p))
    localEnvironmentPair11 p = E.makePair11 (S.Below p) (T p)
      (E.P.canonicalTotal11 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain11 (p : C) = Domains.Construction (unit p)
      (E.constEnv11 (S.Below p)) (localEnvironmentPair11 p)

    localBoundary11 : (m : Model11) (p : C) →
      NormalizedMap (LocalDomain11.unit p) (S.const11 (S.Below p) {X = X})
    localBoundary11 m p = LocalDomain11.boundary p
      (S.const11 (S.Below p) {X = X}) (readEnvPair11 m (S.Below p))

    Choices11 : Model11 → C → Type ℓ
    Choices11 m p = Op.Operators (LocalDomain11.unit p)
      (S.const11 (S.Below p) {X = X}) (localBoundary11 m p)

    Model12 : Type ℓ
    Model12 = Σ Model11 (λ m → (p : C) → rank p ≡ 11 → Choices11 m p)

    model12 : (m : Model11) → ((p : C) → rank p ≡ 11 → Choices11 m p) → Model12
    model12 m choice = m , choice
    previous12 : Model12 → Model11
    previous12 = fst
    choose12 : (m : Model12) → (p : C) → rank p ≡ 11 → Choices11 (previous12 m) p
    choose12 = snd

    modelView12 : Iso Model12
      (Σ Model11 (λ m → (p : C) → rank p ≡ 11 → Choices11 m p))
    modelView12 .Iso.fun m = previous12 m , choose12 m
    modelView12 .Iso.inv m = model12 (fst m) (snd m)
    modelView12 .Iso.sec m = refl
    modelView12 .Iso.ret m = refl

    abstract
      unique12 : isContr Model12
      unique12 = isOfHLevelRetractFromIso 0 modelView12
        (isContrΣ unique11 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain11.equivalence p)
            (S.const11 (S.Below p) {X = X}) (localBoundary11 m p))

    localField12 : (m : Model12) (p : C) (r : rank p ≡ 11)
      (boundary : E.Env11 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv11 p s) →
      Σ X (λ y → readEnv11 (previous12 m) (S.Below p) boundary
        ≡ S.const11 (S.Below p) {X = X} y)
    localField12 m p r boundary s path = fst (choose12 m p r) (s , boundary , path)

    localPoint12 : (m : Model12) (p : C) (r : rank p ≡ 11)
      (boundary : E.Env11 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv11 p s) →
      fst (localField12 m p r boundary s path) ≡ fst (fst (choose12 m p r) (s , boundary , path))
    localPoint12 m p r boundary s path = refl

    module CellNormalization12 (m : Model12) (p : C) (r : rank p ≡ 11) =
      Normalization.Construction (LocalDomain11.unit p)
        (S.const11 (S.Below p) {X = X}) (localBoundary11 (previous12 m) p)
        (choose12 m p r)

    keepCell12 : (m : Model12) (p : C) (r : rank p ≡ 11) (x : X) →
      CellNormalization12.Normal m p r x
    keepCell12 m p r x = CellNormalization12.normal m p r x

    readEnv12 : Model12 → (U : S.Region) → E.Env12 U → S.Cochain12 U X
    readEnv12 m U e = S.cochain12 (readEnv11 (previous12 m) U (E.lowerEnv12 e))
      λ p r u → localField12 m p r
        (E.restrictEnv11 (S.includeFaces u) (E.lowerEnv12 e))
        (E.at12 e p (u p (ident p))) (E.pathEnv12 e p r u)

    keepEnv12 : (m : Model12) (U : S.Region) (x : X) →
      S.const12 U {X = X} x ≡ readEnv12 m U (E.constEnv12 U x)
    keepEnv12 m U x i = S.cochain12 (keepEnv11 (previous12 m) U x i)
      λ p r u → keepCell12 m p r x i

    readEnvPair12 : Model12 → (U : S.Region) →
      NormalizedMap (E.constEnv12 U) (S.const12 U {X = X})
    readEnvPair12 m U = readEnv12 m U , keepEnv12 m U

    sourceEnv12 : (m : Model12) {U V : S.Region} (j : E.P.Include U V) (e : E.Env12 V) →
      S.res12 j {X = X} (readEnv12 m V e) ≡ readEnv12 m U (E.restrictEnv12 j e)
    sourceEnv12 m j e = refl

    readPair12 : Model12 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const12 U {X = X})
    readPair12 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv12 U) (S.const12 U {X = X})
      (E.canonicalPair12 U V propV image) (readEnvPair12 m U)

    read12 : Model12 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain12 U X
    read12 m U V propV image = fst (readPair12 m U V propV image)

    keep12 : (m : Model12) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const12 U {X = X} x ≡ read12 m U V propV image (Target.const9 V {X = X} x)
    keep12 m U V propV image = snd (readPair12 m U V propV image)

    module AmbientComparison12 (m : Model12) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv12 U) (S.const12 U {X = X})
        (E.canonicalPair12 U V propV image)
        (E.canonicalPair12 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient12 U {V = V} {W = W} propV propW j image)
        (readEnvPair12 m U)
    open AmbientComparison12 public using () renaming (comparison to ambientPair12)

    sourceEnvPair12 : (m : Model12) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv12 V) (S.const12 V {X = X})
        (S.res12 j {X = X}) (readEnvPair12 m V)
      ≡ strictPrecomposeNormalized (E.constEnv12 V) (E.restrictEnv12 j)
        (S.const12 U {X = X}) (readEnvPair12 m U)
    sourceEnvPair12 m j = refl

    sourceEnvComposition12 : (m : Model12) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv12 V) (S.const12 V {X = X})
        (S.res12 {U = U} {V = V} j {X = X}) (readEnvPair12 m V)
      ≡ composeNormalized (E.constEnv12 V) (E.constEnv12 U) (S.const12 U {X = X})
          (E.restrictPair12 {U = U} {V = V} j) (readEnvPair12 m U)
    sourceEnvComposition12 m {U = U} {V = V} j i =
      (λ e → readEnv12 m U (E.restrictEnv12 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv12 m U x) i)

    module SourceComparison12 (m : Model12) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env12 V} {U = E.Env12 U}
        {B = S.Cochain12 V X} {D = S.Cochain12 U X}
        (Target.const9 W {X = X})
        (E.constEnv12 V) (E.constEnv12 U) (S.const12 V {X = X})
        (S.res12 {U = U} {V = V} j {X = X})
        (E.canonicalPair12 V W propW image)
        (E.canonicalPair12 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair12 {U = U} {V = V} j)
        (E.canonicalSource12 {U = U} {V = V} j W propW image)
        (readEnvPair12 m V) (readEnvPair12 m U)
        (sourceEnvComposition12 m {U = U} {V = V} j)
    open SourceComparison12 public using ()
      renaming (comparison to sourcePair12; value to source12)

    readerPrefix12 : (m : Model12) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower12 (read12 m U V propV image s)
      ≡ read11 (previous12 m) U V propV image s
    readerPrefix12 m U V propV image s =
      cong (readEnv11 (previous12 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix12 U V propV image))

    prefixEnvPair12 : (m : Model12) (U : S.Region) →
      postcomposeNormalized (E.constEnv12 U) (S.const12 U {X = X})
        S.lower12 (readEnvPair12 m U)
      ≡ strictPrecomposeNormalized (E.constEnv12 U) E.lowerEnv12
        (S.const11 U {X = X}) (readEnvPair11 (previous12 m) U)
    prefixEnvPair12 m U = refl

    prefixPair12 : (m : Model12) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const12 U {X = X})
        S.lower12 (readPair12 m U V propV image)
      ≡ readPair11 (previous12 m) U V propV image
    prefixPair12 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv12 U) (S.const12 U {X = X}) E.lowerEnv12 S.lower12
        (E.canonicalPair12 U V propV image)
        (E.canonicalPair11 U V propV image)
        (E.canonicalPrefix12 U V propV image)
        (readEnvPair12 m U) (readEnvPair11 (previous12 m) U) (prefixEnvPair12 m U)
