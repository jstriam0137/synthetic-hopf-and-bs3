{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation11 where

-- Stage 11. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation10 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData11 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain10; const10; res10; Cochain11; const11; res11; cochain11; lower11)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3; Model4; unique4; readEnv4; keepEnv4; readEnvPair4; sourceEnv4; localBoundary3; Choices3; model4; previous4; choose4; modelView4; localField4; localPoint4; keepCell4; readPair4; read4; keep4; ambientPair4; source4; sourceEnvPair4; sourcePair4; readerPrefix4; prefixEnvPair4; prefixPair4; Model5; unique5; readEnv5; keepEnv5; readEnvPair5; sourceEnv5; localBoundary4; Choices4; model5; previous5; choose5; modelView5; localField5; localPoint5; keepCell5; readPair5; read5; keep5; ambientPair5; source5; sourceEnvPair5; sourcePair5; readerPrefix5; prefixEnvPair5; prefixPair5; Model6; unique6; readEnv6; keepEnv6; readEnvPair6; sourceEnv6; localBoundary5; Choices5; model6; previous6; choose6; modelView6; localField6; localPoint6; keepCell6; readPair6; read6; keep6; ambientPair6; source6; sourceEnvPair6; sourcePair6; readerPrefix6; prefixEnvPair6; prefixPair6; Model7; unique7; readEnv7; keepEnv7; readEnvPair7; sourceEnv7; localBoundary6; Choices6; model7; previous7; choose7; modelView7; localField7; localPoint7; keepCell7; readPair7; read7; keep7; ambientPair7; source7; sourceEnvPair7; sourcePair7; readerPrefix7; prefixEnvPair7; prefixPair7; Model8; unique8; readEnv8; keepEnv8; readEnvPair8; sourceEnv8; localBoundary7; Choices7; model8; previous8; choose8; modelView8; localField8; localPoint8; keepCell8; readPair8; read8; keep8; ambientPair8; source8; sourceEnvPair8; sourcePair8; readerPrefix8; prefixEnvPair8; prefixPair8; Model9; unique9; readEnv9; keepEnv9; readEnvPair9; sourceEnv9; localBoundary8; Choices8; model9; previous9; choose9; modelView9; localField9; localPoint9; keepCell9; readPair9; read9; keep9; ambientPair9; source9; sourceEnvPair9; sourcePair9; readerPrefix9; prefixEnvPair9; prefixPair9; Model10; unique10; readEnv10; keepEnv10; readEnvPair10; sourceEnv10; localBoundary9; Choices9; model10; previous10; choose10; modelView10; localField10; localPoint10; keepCell10; readPair10; read10; keep10; ambientPair10; source10; sourceEnvPair10; sourcePair10; readerPrefix10; prefixEnvPair10; prefixPair10)
    open Prior public

    localEnvironmentPair10 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv10 (S.Below p))
    localEnvironmentPair10 p = E.makePair10 (S.Below p) (T p)
      (E.P.canonicalTotal10 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain10 (p : C) = Domains.Construction (unit p)
      (E.constEnv10 (S.Below p)) (localEnvironmentPair10 p)

    localBoundary10 : (m : Model10) (p : C) →
      NormalizedMap (LocalDomain10.unit p) (S.const10 (S.Below p) {X = X})
    localBoundary10 m p = LocalDomain10.boundary p
      (S.const10 (S.Below p) {X = X}) (readEnvPair10 m (S.Below p))

    Choices10 : Model10 → C → Type ℓ
    Choices10 m p = Op.Operators (LocalDomain10.unit p)
      (S.const10 (S.Below p) {X = X}) (localBoundary10 m p)

    Model11 : Type ℓ
    Model11 = Σ Model10 (λ m → (p : C) → rank p ≡ 10 → Choices10 m p)

    model11 : (m : Model10) → ((p : C) → rank p ≡ 10 → Choices10 m p) → Model11
    model11 m choice = m , choice
    previous11 : Model11 → Model10
    previous11 = fst
    choose11 : (m : Model11) → (p : C) → rank p ≡ 10 → Choices10 (previous11 m) p
    choose11 = snd

    modelView11 : Iso Model11
      (Σ Model10 (λ m → (p : C) → rank p ≡ 10 → Choices10 m p))
    modelView11 .Iso.fun m = previous11 m , choose11 m
    modelView11 .Iso.inv m = model11 (fst m) (snd m)
    modelView11 .Iso.sec m = refl
    modelView11 .Iso.ret m = refl

    abstract
      unique11 : isContr Model11
      unique11 = isOfHLevelRetractFromIso 0 modelView11
        (isContrΣ unique10 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain10.equivalence p)
            (S.const10 (S.Below p) {X = X}) (localBoundary10 m p))

    localField11 : (m : Model11) (p : C) (r : rank p ≡ 10)
      (boundary : E.Env10 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv10 p s) →
      Σ X (λ y → readEnv10 (previous11 m) (S.Below p) boundary
        ≡ S.const10 (S.Below p) {X = X} y)
    localField11 m p r boundary s path = fst (choose11 m p r) (s , boundary , path)

    localPoint11 : (m : Model11) (p : C) (r : rank p ≡ 10)
      (boundary : E.Env10 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv10 p s) →
      fst (localField11 m p r boundary s path) ≡ fst (fst (choose11 m p r) (s , boundary , path))
    localPoint11 m p r boundary s path = refl

    module CellNormalization11 (m : Model11) (p : C) (r : rank p ≡ 10) =
      Normalization.Construction (LocalDomain10.unit p)
        (S.const10 (S.Below p) {X = X}) (localBoundary10 (previous11 m) p)
        (choose11 m p r)

    keepCell11 : (m : Model11) (p : C) (r : rank p ≡ 10) (x : X) →
      CellNormalization11.Normal m p r x
    keepCell11 m p r x = CellNormalization11.normal m p r x

    readEnv11 : Model11 → (U : S.Region) → E.Env11 U → S.Cochain11 U X
    readEnv11 m U e = S.cochain11 (readEnv10 (previous11 m) U (E.lowerEnv11 e))
      λ p r u → localField11 m p r
        (E.restrictEnv10 (S.includeFaces u) (E.lowerEnv11 e))
        (E.at11 e p (u p (ident p))) (E.pathEnv11 e p r u)

    keepEnv11 : (m : Model11) (U : S.Region) (x : X) →
      S.const11 U {X = X} x ≡ readEnv11 m U (E.constEnv11 U x)
    keepEnv11 m U x i = S.cochain11 (keepEnv10 (previous11 m) U x i)
      λ p r u → keepCell11 m p r x i

    readEnvPair11 : Model11 → (U : S.Region) →
      NormalizedMap (E.constEnv11 U) (S.const11 U {X = X})
    readEnvPair11 m U = readEnv11 m U , keepEnv11 m U

    sourceEnv11 : (m : Model11) {U V : S.Region} (j : E.P.Include U V) (e : E.Env11 V) →
      S.res11 j {X = X} (readEnv11 m V e) ≡ readEnv11 m U (E.restrictEnv11 j e)
    sourceEnv11 m j e = refl

    readPair11 : Model11 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const11 U {X = X})
    readPair11 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv11 U) (S.const11 U {X = X})
      (E.canonicalPair11 U V propV image) (readEnvPair11 m U)

    read11 : Model11 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain11 U X
    read11 m U V propV image = fst (readPair11 m U V propV image)

    keep11 : (m : Model11) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const11 U {X = X} x ≡ read11 m U V propV image (Target.const9 V {X = X} x)
    keep11 m U V propV image = snd (readPair11 m U V propV image)

    module AmbientComparison11 (m : Model11) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv11 U) (S.const11 U {X = X})
        (E.canonicalPair11 U V propV image)
        (E.canonicalPair11 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient11 U {V = V} {W = W} propV propW j image)
        (readEnvPair11 m U)
    open AmbientComparison11 public using () renaming (comparison to ambientPair11)

    sourceEnvPair11 : (m : Model11) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv11 V) (S.const11 V {X = X})
        (S.res11 j {X = X}) (readEnvPair11 m V)
      ≡ strictPrecomposeNormalized (E.constEnv11 V) (E.restrictEnv11 j)
        (S.const11 U {X = X}) (readEnvPair11 m U)
    sourceEnvPair11 m j = refl

    sourceEnvComposition11 : (m : Model11) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv11 V) (S.const11 V {X = X})
        (S.res11 {U = U} {V = V} j {X = X}) (readEnvPair11 m V)
      ≡ composeNormalized (E.constEnv11 V) (E.constEnv11 U) (S.const11 U {X = X})
          (E.restrictPair11 {U = U} {V = V} j) (readEnvPair11 m U)
    sourceEnvComposition11 m {U = U} {V = V} j i =
      (λ e → readEnv11 m U (E.restrictEnv11 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv11 m U x) i)

    module SourceComparison11 (m : Model11) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env11 V} {U = E.Env11 U}
        {B = S.Cochain11 V X} {D = S.Cochain11 U X}
        (Target.const9 W {X = X})
        (E.constEnv11 V) (E.constEnv11 U) (S.const11 V {X = X})
        (S.res11 {U = U} {V = V} j {X = X})
        (E.canonicalPair11 V W propW image)
        (E.canonicalPair11 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair11 {U = U} {V = V} j)
        (E.canonicalSource11 {U = U} {V = V} j W propW image)
        (readEnvPair11 m V) (readEnvPair11 m U)
        (sourceEnvComposition11 m {U = U} {V = V} j)
    open SourceComparison11 public using ()
      renaming (comparison to sourcePair11; value to source11)

    readerPrefix11 : (m : Model11) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower11 (read11 m U V propV image s)
      ≡ read10 (previous11 m) U V propV image s
    readerPrefix11 m U V propV image s =
      cong (readEnv10 (previous11 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix11 U V propV image))

    prefixEnvPair11 : (m : Model11) (U : S.Region) →
      postcomposeNormalized (E.constEnv11 U) (S.const11 U {X = X})
        S.lower11 (readEnvPair11 m U)
      ≡ strictPrecomposeNormalized (E.constEnv11 U) E.lowerEnv11
        (S.const10 U {X = X}) (readEnvPair10 (previous11 m) U)
    prefixEnvPair11 m U = refl

    prefixPair11 : (m : Model11) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const11 U {X = X})
        S.lower11 (readPair11 m U V propV image)
      ≡ readPair10 (previous11 m) U V propV image
    prefixPair11 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv11 U) (S.const11 U {X = X}) E.lowerEnv11 S.lower11
        (E.canonicalPair11 U V propV image)
        (E.canonicalPair10 U V propV image)
        (E.canonicalPrefix11 U V propV image)
        (readEnvPair11 m U) (readEnvPair10 (previous11 m) U) (prefixEnvPair11 m U)
