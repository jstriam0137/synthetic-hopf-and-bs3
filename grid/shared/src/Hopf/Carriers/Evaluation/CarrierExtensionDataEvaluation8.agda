{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation8 where

-- Stage 8. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation7 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData8 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain8; const8; res8; Cochain7; const7; res7; cochain8; lower8)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3; Model4; unique4; readEnv4; keepEnv4; readEnvPair4; sourceEnv4; localBoundary3; Choices3; model4; previous4; choose4; modelView4; localField4; localPoint4; keepCell4; readPair4; read4; keep4; ambientPair4; source4; sourceEnvPair4; sourcePair4; readerPrefix4; prefixEnvPair4; prefixPair4; Model5; unique5; readEnv5; keepEnv5; readEnvPair5; sourceEnv5; localBoundary4; Choices4; model5; previous5; choose5; modelView5; localField5; localPoint5; keepCell5; readPair5; read5; keep5; ambientPair5; source5; sourceEnvPair5; sourcePair5; readerPrefix5; prefixEnvPair5; prefixPair5; Model6; unique6; readEnv6; keepEnv6; readEnvPair6; sourceEnv6; localBoundary5; Choices5; model6; previous6; choose6; modelView6; localField6; localPoint6; keepCell6; readPair6; read6; keep6; ambientPair6; source6; sourceEnvPair6; sourcePair6; readerPrefix6; prefixEnvPair6; prefixPair6; Model7; unique7; readEnv7; keepEnv7; readEnvPair7; sourceEnv7; localBoundary6; Choices6; model7; previous7; choose7; modelView7; localField7; localPoint7; keepCell7; readPair7; read7; keep7; ambientPair7; source7; sourceEnvPair7; sourcePair7; readerPrefix7; prefixEnvPair7; prefixPair7)
    open Prior public

    localEnvironmentPair7 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv7 (S.Below p))
    localEnvironmentPair7 p = E.makePair7 (S.Below p) (T p)
      (E.P.canonicalTotal7 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain7 (p : C) = Domains.Construction (unit p)
      (E.constEnv7 (S.Below p)) (localEnvironmentPair7 p)

    localBoundary7 : (m : Model7) (p : C) →
      NormalizedMap (LocalDomain7.unit p) (S.const7 (S.Below p) {X = X})
    localBoundary7 m p = LocalDomain7.boundary p
      (S.const7 (S.Below p) {X = X}) (readEnvPair7 m (S.Below p))

    Choices7 : Model7 → C → Type ℓ
    Choices7 m p = Op.Operators (LocalDomain7.unit p)
      (S.const7 (S.Below p) {X = X}) (localBoundary7 m p)

    Model8 : Type ℓ
    Model8 = Σ Model7 (λ m → (p : C) → rank p ≡ 7 → Choices7 m p)

    model8 : (m : Model7) → ((p : C) → rank p ≡ 7 → Choices7 m p) → Model8
    model8 m choice = m , choice
    previous8 : Model8 → Model7
    previous8 = fst
    choose8 : (m : Model8) → (p : C) → rank p ≡ 7 → Choices7 (previous8 m) p
    choose8 = snd

    modelView8 : Iso Model8
      (Σ Model7 (λ m → (p : C) → rank p ≡ 7 → Choices7 m p))
    modelView8 .Iso.fun m = previous8 m , choose8 m
    modelView8 .Iso.inv m = model8 (fst m) (snd m)
    modelView8 .Iso.sec m = refl
    modelView8 .Iso.ret m = refl

    abstract
      unique8 : isContr Model8
      unique8 = isOfHLevelRetractFromIso 0 modelView8
        (isContrΣ unique7 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain7.equivalence p)
            (S.const7 (S.Below p) {X = X}) (localBoundary7 m p))

    localField8 : (m : Model8) (p : C) (r : rank p ≡ 7)
      (boundary : E.Env7 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv7 p s) →
      Σ X (λ y → readEnv7 (previous8 m) (S.Below p) boundary
        ≡ S.const7 (S.Below p) {X = X} y)
    localField8 m p r boundary s path = fst (choose8 m p r) (s , boundary , path)

    localPoint8 : (m : Model8) (p : C) (r : rank p ≡ 7)
      (boundary : E.Env7 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv7 p s) →
      fst (localField8 m p r boundary s path) ≡ fst (fst (choose8 m p r) (s , boundary , path))
    localPoint8 m p r boundary s path = refl

    module CellNormalization8 (m : Model8) (p : C) (r : rank p ≡ 7) =
      Normalization.Construction (LocalDomain7.unit p)
        (S.const7 (S.Below p) {X = X}) (localBoundary7 (previous8 m) p)
        (choose8 m p r)

    keepCell8 : (m : Model8) (p : C) (r : rank p ≡ 7) (x : X) →
      CellNormalization8.Normal m p r x
    keepCell8 m p r x = CellNormalization8.normal m p r x

    readEnv8 : Model8 → (U : S.Region) → E.Env8 U → S.Cochain8 U X
    readEnv8 m U e = S.cochain8 (readEnv7 (previous8 m) U (E.lowerEnv8 e))
      λ p r u → localField8 m p r
        (E.restrictEnv7 (S.includeFaces u) (E.lowerEnv8 e))
        (E.at8 e p (u p (ident p))) (E.pathEnv8 e p r u)

    keepEnv8 : (m : Model8) (U : S.Region) (x : X) →
      S.const8 U {X = X} x ≡ readEnv8 m U (E.constEnv8 U x)
    keepEnv8 m U x i = S.cochain8 (keepEnv7 (previous8 m) U x i)
      λ p r u → keepCell8 m p r x i

    readEnvPair8 : Model8 → (U : S.Region) →
      NormalizedMap (E.constEnv8 U) (S.const8 U {X = X})
    readEnvPair8 m U = readEnv8 m U , keepEnv8 m U

    sourceEnv8 : (m : Model8) {U V : S.Region} (j : E.P.Include U V) (e : E.Env8 V) →
      S.res8 j {X = X} (readEnv8 m V e) ≡ readEnv8 m U (E.restrictEnv8 j e)
    sourceEnv8 m j e = refl

    readPair8 : Model8 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const8 U {X = X})
    readPair8 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv8 U) (S.const8 U {X = X})
      (E.canonicalPair8 U V propV image) (readEnvPair8 m U)

    read8 : Model8 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain8 U X
    read8 m U V propV image = fst (readPair8 m U V propV image)

    keep8 : (m : Model8) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const8 U {X = X} x ≡ read8 m U V propV image (Target.const9 V {X = X} x)
    keep8 m U V propV image = snd (readPair8 m U V propV image)

    module AmbientComparison8 (m : Model8) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv8 U) (S.const8 U {X = X})
        (E.canonicalPair8 U V propV image)
        (E.canonicalPair8 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient8 U {V = V} {W = W} propV propW j image)
        (readEnvPair8 m U)
    open AmbientComparison8 public using () renaming (comparison to ambientPair8)

    sourceEnvPair8 : (m : Model8) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv8 V) (S.const8 V {X = X})
        (S.res8 j {X = X}) (readEnvPair8 m V)
      ≡ strictPrecomposeNormalized (E.constEnv8 V) (E.restrictEnv8 j)
        (S.const8 U {X = X}) (readEnvPair8 m U)
    sourceEnvPair8 m j = refl

    sourceEnvComposition8 : (m : Model8) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv8 V) (S.const8 V {X = X})
        (S.res8 {U = U} {V = V} j {X = X}) (readEnvPair8 m V)
      ≡ composeNormalized (E.constEnv8 V) (E.constEnv8 U) (S.const8 U {X = X})
          (E.restrictPair8 {U = U} {V = V} j) (readEnvPair8 m U)
    sourceEnvComposition8 m {U = U} {V = V} j i =
      (λ e → readEnv8 m U (E.restrictEnv8 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv8 m U x) i)

    module SourceComparison8 (m : Model8) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env8 V} {U = E.Env8 U}
        {B = S.Cochain8 V X} {D = S.Cochain8 U X}
        (Target.const9 W {X = X})
        (E.constEnv8 V) (E.constEnv8 U) (S.const8 V {X = X})
        (S.res8 {U = U} {V = V} j {X = X})
        (E.canonicalPair8 V W propW image)
        (E.canonicalPair8 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair8 {U = U} {V = V} j)
        (E.canonicalSource8 {U = U} {V = V} j W propW image)
        (readEnvPair8 m V) (readEnvPair8 m U)
        (sourceEnvComposition8 m {U = U} {V = V} j)
    open SourceComparison8 public using ()
      renaming (comparison to sourcePair8; value to source8)

    readerPrefix8 : (m : Model8) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower8 (read8 m U V propV image s)
      ≡ read7 (previous8 m) U V propV image s
    readerPrefix8 m U V propV image s =
      cong (readEnv7 (previous8 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix8 U V propV image))

    prefixEnvPair8 : (m : Model8) (U : S.Region) →
      postcomposeNormalized (E.constEnv8 U) (S.const8 U {X = X})
        S.lower8 (readEnvPair8 m U)
      ≡ strictPrecomposeNormalized (E.constEnv8 U) E.lowerEnv8
        (S.const7 U {X = X}) (readEnvPair7 (previous8 m) U)
    prefixEnvPair8 m U = refl

    prefixPair8 : (m : Model8) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const8 U {X = X})
        S.lower8 (readPair8 m U V propV image)
      ≡ readPair7 (previous8 m) U V propV image
    prefixPair8 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv8 U) (S.const8 U {X = X}) E.lowerEnv8 S.lower8
        (E.canonicalPair8 U V propV image)
        (E.canonicalPair7 U V propV image)
        (E.canonicalPrefix8 U V propV image)
        (readEnvPair8 m U) (readEnvPair7 (previous8 m) U) (prefixEnvPair8 m U)
