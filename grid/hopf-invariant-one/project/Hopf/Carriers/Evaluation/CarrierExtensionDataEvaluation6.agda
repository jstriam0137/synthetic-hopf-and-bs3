{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation6 where

-- Stage 6. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation5 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData6 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain5; const5; res5; Cochain6; const6; res6; cochain6; lower6)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3; Model4; unique4; readEnv4; keepEnv4; readEnvPair4; sourceEnv4; localBoundary3; Choices3; model4; previous4; choose4; modelView4; localField4; localPoint4; keepCell4; readPair4; read4; keep4; ambientPair4; source4; sourceEnvPair4; sourcePair4; readerPrefix4; prefixEnvPair4; prefixPair4; Model5; unique5; readEnv5; keepEnv5; readEnvPair5; sourceEnv5; localBoundary4; Choices4; model5; previous5; choose5; modelView5; localField5; localPoint5; keepCell5; readPair5; read5; keep5; ambientPair5; source5; sourceEnvPair5; sourcePair5; readerPrefix5; prefixEnvPair5; prefixPair5)
    open Prior public

    localEnvironmentPair5 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv5 (S.Below p))
    localEnvironmentPair5 p = E.makePair5 (S.Below p) (T p)
      (E.P.canonicalTotal5 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain5 (p : C) = Domains.Construction (unit p)
      (E.constEnv5 (S.Below p)) (localEnvironmentPair5 p)

    localBoundary5 : (m : Model5) (p : C) →
      NormalizedMap (LocalDomain5.unit p) (S.const5 (S.Below p) {X = X})
    localBoundary5 m p = LocalDomain5.boundary p
      (S.const5 (S.Below p) {X = X}) (readEnvPair5 m (S.Below p))

    Choices5 : Model5 → C → Type ℓ
    Choices5 m p = Op.Operators (LocalDomain5.unit p)
      (S.const5 (S.Below p) {X = X}) (localBoundary5 m p)

    Model6 : Type ℓ
    Model6 = Σ Model5 (λ m → (p : C) → rank p ≡ 5 → Choices5 m p)

    model6 : (m : Model5) → ((p : C) → rank p ≡ 5 → Choices5 m p) → Model6
    model6 m choice = m , choice
    previous6 : Model6 → Model5
    previous6 = fst
    choose6 : (m : Model6) → (p : C) → rank p ≡ 5 → Choices5 (previous6 m) p
    choose6 = snd

    modelView6 : Iso Model6
      (Σ Model5 (λ m → (p : C) → rank p ≡ 5 → Choices5 m p))
    modelView6 .Iso.fun m = previous6 m , choose6 m
    modelView6 .Iso.inv m = model6 (fst m) (snd m)
    modelView6 .Iso.sec m = refl
    modelView6 .Iso.ret m = refl

    abstract
      unique6 : isContr Model6
      unique6 = isOfHLevelRetractFromIso 0 modelView6
        (isContrΣ unique5 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain5.equivalence p)
            (S.const5 (S.Below p) {X = X}) (localBoundary5 m p))

    localField6 : (m : Model6) (p : C) (r : rank p ≡ 5)
      (boundary : E.Env5 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv5 p s) →
      Σ X (λ y → readEnv5 (previous6 m) (S.Below p) boundary
        ≡ S.const5 (S.Below p) {X = X} y)
    localField6 m p r boundary s path = fst (choose6 m p r) (s , boundary , path)

    localPoint6 : (m : Model6) (p : C) (r : rank p ≡ 5)
      (boundary : E.Env5 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv5 p s) →
      fst (localField6 m p r boundary s path) ≡ fst (fst (choose6 m p r) (s , boundary , path))
    localPoint6 m p r boundary s path = refl

    module CellNormalization6 (m : Model6) (p : C) (r : rank p ≡ 5) =
      Normalization.Construction (LocalDomain5.unit p)
        (S.const5 (S.Below p) {X = X}) (localBoundary5 (previous6 m) p)
        (choose6 m p r)

    keepCell6 : (m : Model6) (p : C) (r : rank p ≡ 5) (x : X) →
      CellNormalization6.Normal m p r x
    keepCell6 m p r x = CellNormalization6.normal m p r x

    readEnv6 : Model6 → (U : S.Region) → E.Env6 U → S.Cochain6 U X
    readEnv6 m U e = S.cochain6 (readEnv5 (previous6 m) U (E.lowerEnv6 e))
      λ p r u → localField6 m p r
        (E.restrictEnv5 (S.includeFaces u) (E.lowerEnv6 e))
        (E.at6 e p (u p (ident p))) (E.pathEnv6 e p r u)

    keepEnv6 : (m : Model6) (U : S.Region) (x : X) →
      S.const6 U {X = X} x ≡ readEnv6 m U (E.constEnv6 U x)
    keepEnv6 m U x i = S.cochain6 (keepEnv5 (previous6 m) U x i)
      λ p r u → keepCell6 m p r x i

    readEnvPair6 : Model6 → (U : S.Region) →
      NormalizedMap (E.constEnv6 U) (S.const6 U {X = X})
    readEnvPair6 m U = readEnv6 m U , keepEnv6 m U

    sourceEnv6 : (m : Model6) {U V : S.Region} (j : E.P.Include U V) (e : E.Env6 V) →
      S.res6 j {X = X} (readEnv6 m V e) ≡ readEnv6 m U (E.restrictEnv6 j e)
    sourceEnv6 m j e = refl

    readPair6 : Model6 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const6 U {X = X})
    readPair6 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv6 U) (S.const6 U {X = X})
      (E.canonicalPair6 U V propV image) (readEnvPair6 m U)

    read6 : Model6 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain6 U X
    read6 m U V propV image = fst (readPair6 m U V propV image)

    keep6 : (m : Model6) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const6 U {X = X} x ≡ read6 m U V propV image (Target.const9 V {X = X} x)
    keep6 m U V propV image = snd (readPair6 m U V propV image)

    module AmbientComparison6 (m : Model6) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv6 U) (S.const6 U {X = X})
        (E.canonicalPair6 U V propV image)
        (E.canonicalPair6 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient6 U {V = V} {W = W} propV propW j image)
        (readEnvPair6 m U)
    open AmbientComparison6 public using () renaming (comparison to ambientPair6)

    sourceEnvPair6 : (m : Model6) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv6 V) (S.const6 V {X = X})
        (S.res6 j {X = X}) (readEnvPair6 m V)
      ≡ strictPrecomposeNormalized (E.constEnv6 V) (E.restrictEnv6 j)
        (S.const6 U {X = X}) (readEnvPair6 m U)
    sourceEnvPair6 m j = refl

    sourceEnvComposition6 : (m : Model6) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv6 V) (S.const6 V {X = X})
        (S.res6 {U = U} {V = V} j {X = X}) (readEnvPair6 m V)
      ≡ composeNormalized (E.constEnv6 V) (E.constEnv6 U) (S.const6 U {X = X})
          (E.restrictPair6 {U = U} {V = V} j) (readEnvPair6 m U)
    sourceEnvComposition6 m {U = U} {V = V} j i =
      (λ e → readEnv6 m U (E.restrictEnv6 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv6 m U x) i)

    module SourceComparison6 (m : Model6) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env6 V} {U = E.Env6 U}
        {B = S.Cochain6 V X} {D = S.Cochain6 U X}
        (Target.const9 W {X = X})
        (E.constEnv6 V) (E.constEnv6 U) (S.const6 V {X = X})
        (S.res6 {U = U} {V = V} j {X = X})
        (E.canonicalPair6 V W propW image)
        (E.canonicalPair6 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair6 {U = U} {V = V} j)
        (E.canonicalSource6 {U = U} {V = V} j W propW image)
        (readEnvPair6 m V) (readEnvPair6 m U)
        (sourceEnvComposition6 m {U = U} {V = V} j)
    open SourceComparison6 public using ()
      renaming (comparison to sourcePair6; value to source6)

    readerPrefix6 : (m : Model6) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower6 (read6 m U V propV image s)
      ≡ read5 (previous6 m) U V propV image s
    readerPrefix6 m U V propV image s =
      cong (readEnv5 (previous6 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix6 U V propV image))

    prefixEnvPair6 : (m : Model6) (U : S.Region) →
      postcomposeNormalized (E.constEnv6 U) (S.const6 U {X = X})
        S.lower6 (readEnvPair6 m U)
      ≡ strictPrecomposeNormalized (E.constEnv6 U) E.lowerEnv6
        (S.const5 U {X = X}) (readEnvPair5 (previous6 m) U)
    prefixEnvPair6 m U = refl

    prefixPair6 : (m : Model6) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const6 U {X = X})
        S.lower6 (readPair6 m U V propV image)
      ≡ readPair5 (previous6 m) U V propV image
    prefixPair6 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv6 U) (S.const6 U {X = X}) E.lowerEnv6 S.lower6
        (E.canonicalPair6 U V propV image)
        (E.canonicalPair5 U V propV image)
        (E.canonicalPrefix6 U V propV image)
        (readEnvPair6 m U) (readEnvPair5 (previous6 m) U) (prefixEnvPair6 m U)
