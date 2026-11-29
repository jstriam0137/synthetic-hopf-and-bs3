{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation7 where

-- Stage 7. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation6 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData7 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain6; const6; res6; Cochain7; const7; res7; cochain7; lower7)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3; Model4; unique4; readEnv4; keepEnv4; readEnvPair4; sourceEnv4; localBoundary3; Choices3; model4; previous4; choose4; modelView4; localField4; localPoint4; keepCell4; readPair4; read4; keep4; ambientPair4; source4; sourceEnvPair4; sourcePair4; readerPrefix4; prefixEnvPair4; prefixPair4; Model5; unique5; readEnv5; keepEnv5; readEnvPair5; sourceEnv5; localBoundary4; Choices4; model5; previous5; choose5; modelView5; localField5; localPoint5; keepCell5; readPair5; read5; keep5; ambientPair5; source5; sourceEnvPair5; sourcePair5; readerPrefix5; prefixEnvPair5; prefixPair5; Model6; unique6; readEnv6; keepEnv6; readEnvPair6; sourceEnv6; localBoundary5; Choices5; model6; previous6; choose6; modelView6; localField6; localPoint6; keepCell6; readPair6; read6; keep6; ambientPair6; source6; sourceEnvPair6; sourcePair6; readerPrefix6; prefixEnvPair6; prefixPair6)
    open Prior public

    localEnvironmentPair6 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv6 (S.Below p))
    localEnvironmentPair6 p = E.makePair6 (S.Below p) (T p)
      (E.P.canonicalTotal6 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain6 (p : C) = Domains.Construction (unit p)
      (E.constEnv6 (S.Below p)) (localEnvironmentPair6 p)

    localBoundary6 : (m : Model6) (p : C) →
      NormalizedMap (LocalDomain6.unit p) (S.const6 (S.Below p) {X = X})
    localBoundary6 m p = LocalDomain6.boundary p
      (S.const6 (S.Below p) {X = X}) (readEnvPair6 m (S.Below p))

    Choices6 : Model6 → C → Type ℓ
    Choices6 m p = Op.Operators (LocalDomain6.unit p)
      (S.const6 (S.Below p) {X = X}) (localBoundary6 m p)

    Model7 : Type ℓ
    Model7 = Σ Model6 (λ m → (p : C) → rank p ≡ 6 → Choices6 m p)

    model7 : (m : Model6) → ((p : C) → rank p ≡ 6 → Choices6 m p) → Model7
    model7 m choice = m , choice
    previous7 : Model7 → Model6
    previous7 = fst
    choose7 : (m : Model7) → (p : C) → rank p ≡ 6 → Choices6 (previous7 m) p
    choose7 = snd

    modelView7 : Iso Model7
      (Σ Model6 (λ m → (p : C) → rank p ≡ 6 → Choices6 m p))
    modelView7 .Iso.fun m = previous7 m , choose7 m
    modelView7 .Iso.inv m = model7 (fst m) (snd m)
    modelView7 .Iso.sec m = refl
    modelView7 .Iso.ret m = refl

    abstract
      unique7 : isContr Model7
      unique7 = isOfHLevelRetractFromIso 0 modelView7
        (isContrΣ unique6 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain6.equivalence p)
            (S.const6 (S.Below p) {X = X}) (localBoundary6 m p))

    localField7 : (m : Model7) (p : C) (r : rank p ≡ 6)
      (boundary : E.Env6 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv6 p s) →
      Σ X (λ y → readEnv6 (previous7 m) (S.Below p) boundary
        ≡ S.const6 (S.Below p) {X = X} y)
    localField7 m p r boundary s path = fst (choose7 m p r) (s , boundary , path)

    localPoint7 : (m : Model7) (p : C) (r : rank p ≡ 6)
      (boundary : E.Env6 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv6 p s) →
      fst (localField7 m p r boundary s path) ≡ fst (fst (choose7 m p r) (s , boundary , path))
    localPoint7 m p r boundary s path = refl

    module CellNormalization7 (m : Model7) (p : C) (r : rank p ≡ 6) =
      Normalization.Construction (LocalDomain6.unit p)
        (S.const6 (S.Below p) {X = X}) (localBoundary6 (previous7 m) p)
        (choose7 m p r)

    keepCell7 : (m : Model7) (p : C) (r : rank p ≡ 6) (x : X) →
      CellNormalization7.Normal m p r x
    keepCell7 m p r x = CellNormalization7.normal m p r x

    readEnv7 : Model7 → (U : S.Region) → E.Env7 U → S.Cochain7 U X
    readEnv7 m U e = S.cochain7 (readEnv6 (previous7 m) U (E.lowerEnv7 e))
      λ p r u → localField7 m p r
        (E.restrictEnv6 (S.includeFaces u) (E.lowerEnv7 e))
        (E.at7 e p (u p (ident p))) (E.pathEnv7 e p r u)

    keepEnv7 : (m : Model7) (U : S.Region) (x : X) →
      S.const7 U {X = X} x ≡ readEnv7 m U (E.constEnv7 U x)
    keepEnv7 m U x i = S.cochain7 (keepEnv6 (previous7 m) U x i)
      λ p r u → keepCell7 m p r x i

    readEnvPair7 : Model7 → (U : S.Region) →
      NormalizedMap (E.constEnv7 U) (S.const7 U {X = X})
    readEnvPair7 m U = readEnv7 m U , keepEnv7 m U

    sourceEnv7 : (m : Model7) {U V : S.Region} (j : E.P.Include U V) (e : E.Env7 V) →
      S.res7 j {X = X} (readEnv7 m V e) ≡ readEnv7 m U (E.restrictEnv7 j e)
    sourceEnv7 m j e = refl

    readPair7 : Model7 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const7 U {X = X})
    readPair7 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv7 U) (S.const7 U {X = X})
      (E.canonicalPair7 U V propV image) (readEnvPair7 m U)

    read7 : Model7 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain7 U X
    read7 m U V propV image = fst (readPair7 m U V propV image)

    keep7 : (m : Model7) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const7 U {X = X} x ≡ read7 m U V propV image (Target.const9 V {X = X} x)
    keep7 m U V propV image = snd (readPair7 m U V propV image)

    module AmbientComparison7 (m : Model7) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv7 U) (S.const7 U {X = X})
        (E.canonicalPair7 U V propV image)
        (E.canonicalPair7 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient7 U {V = V} {W = W} propV propW j image)
        (readEnvPair7 m U)
    open AmbientComparison7 public using () renaming (comparison to ambientPair7)

    sourceEnvPair7 : (m : Model7) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv7 V) (S.const7 V {X = X})
        (S.res7 j {X = X}) (readEnvPair7 m V)
      ≡ strictPrecomposeNormalized (E.constEnv7 V) (E.restrictEnv7 j)
        (S.const7 U {X = X}) (readEnvPair7 m U)
    sourceEnvPair7 m j = refl

    sourceEnvComposition7 : (m : Model7) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv7 V) (S.const7 V {X = X})
        (S.res7 {U = U} {V = V} j {X = X}) (readEnvPair7 m V)
      ≡ composeNormalized (E.constEnv7 V) (E.constEnv7 U) (S.const7 U {X = X})
          (E.restrictPair7 {U = U} {V = V} j) (readEnvPair7 m U)
    sourceEnvComposition7 m {U = U} {V = V} j i =
      (λ e → readEnv7 m U (E.restrictEnv7 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv7 m U x) i)

    module SourceComparison7 (m : Model7) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env7 V} {U = E.Env7 U}
        {B = S.Cochain7 V X} {D = S.Cochain7 U X}
        (Target.const9 W {X = X})
        (E.constEnv7 V) (E.constEnv7 U) (S.const7 V {X = X})
        (S.res7 {U = U} {V = V} j {X = X})
        (E.canonicalPair7 V W propW image)
        (E.canonicalPair7 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair7 {U = U} {V = V} j)
        (E.canonicalSource7 {U = U} {V = V} j W propW image)
        (readEnvPair7 m V) (readEnvPair7 m U)
        (sourceEnvComposition7 m {U = U} {V = V} j)
    open SourceComparison7 public using ()
      renaming (comparison to sourcePair7; value to source7)

    readerPrefix7 : (m : Model7) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower7 (read7 m U V propV image s)
      ≡ read6 (previous7 m) U V propV image s
    readerPrefix7 m U V propV image s =
      cong (readEnv6 (previous7 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix7 U V propV image))

    prefixEnvPair7 : (m : Model7) (U : S.Region) →
      postcomposeNormalized (E.constEnv7 U) (S.const7 U {X = X})
        S.lower7 (readEnvPair7 m U)
      ≡ strictPrecomposeNormalized (E.constEnv7 U) E.lowerEnv7
        (S.const6 U {X = X}) (readEnvPair6 (previous7 m) U)
    prefixEnvPair7 m U = refl

    prefixPair7 : (m : Model7) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const7 U {X = X})
        S.lower7 (readPair7 m U V propV image)
      ≡ readPair6 (previous7 m) U V propV image
    prefixPair7 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv7 U) (S.const7 U {X = X}) E.lowerEnv7 S.lower7
        (E.canonicalPair7 U V propV image)
        (E.canonicalPair6 U V propV image)
        (E.canonicalPrefix7 U V propV image)
        (readEnvPair7 m U) (readEnvPair6 (previous7 m) U) (prefixEnvPair7 m U)
