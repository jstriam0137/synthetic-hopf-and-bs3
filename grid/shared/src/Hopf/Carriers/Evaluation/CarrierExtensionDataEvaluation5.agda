{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation5 where

-- Stage 5. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation4 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData5 as Environments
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain4; const4; res4; Cochain5; const5; res5; cochain5; lower5)
  module Target = E.Target
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model1; unique1; readEnv1; keepEnv1; readEnvPair1; sourceEnv1; localBoundary0; Choices0; Model2; unique2; readEnv2; keepEnv2; readEnvPair2; sourceEnv2; localBoundary1; Choices1; model2; previous2; choose2; modelView2; localField2; localPoint2; keepCell2; readPair2; read2; keep2; ambientPair2; source2; sourceEnvPair2; sourcePair2; Model3; unique3; readEnv3; keepEnv3; readEnvPair3; sourceEnv3; localBoundary2; Choices2; model3; previous3; choose3; modelView3; localField3; localPoint3; keepCell3; readPair3; read3; keep3; ambientPair3; source3; sourceEnvPair3; sourcePair3; readerPrefix3; prefixEnvPair3; prefixPair3; Model4; unique4; readEnv4; keepEnv4; readEnvPair4; sourceEnv4; localBoundary3; Choices3; model4; previous4; choose4; modelView4; localField4; localPoint4; keepCell4; readPair4; read4; keep4; ambientPair4; source4; sourceEnvPair4; sourcePair4; readerPrefix4; prefixEnvPair4; prefixPair4)
    open Prior public

    localEnvironmentPair4 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv4 (S.Below p))
    localEnvironmentPair4 p = E.makePair4 (S.Below p) (T p)
      (E.P.canonicalTotal4 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    module LocalDomain4 (p : C) = Domains.Construction (unit p)
      (E.constEnv4 (S.Below p)) (localEnvironmentPair4 p)

    localBoundary4 : (m : Model4) (p : C) →
      NormalizedMap (LocalDomain4.unit p) (S.const4 (S.Below p) {X = X})
    localBoundary4 m p = LocalDomain4.boundary p
      (S.const4 (S.Below p) {X = X}) (readEnvPair4 m (S.Below p))

    Choices4 : Model4 → C → Type ℓ
    Choices4 m p = Op.Operators (LocalDomain4.unit p)
      (S.const4 (S.Below p) {X = X}) (localBoundary4 m p)

    Model5 : Type ℓ
    Model5 = Σ Model4 (λ m → (p : C) → rank p ≡ 4 → Choices4 m p)

    model5 : (m : Model4) → ((p : C) → rank p ≡ 4 → Choices4 m p) → Model5
    model5 m choice = m , choice
    previous5 : Model5 → Model4
    previous5 = fst
    choose5 : (m : Model5) → (p : C) → rank p ≡ 4 → Choices4 (previous5 m) p
    choose5 = snd

    modelView5 : Iso Model5
      (Σ Model4 (λ m → (p : C) → rank p ≡ 4 → Choices4 m p))
    modelView5 .Iso.fun m = previous5 m , choose5 m
    modelView5 .Iso.inv m = model5 (fst m) (snd m)
    modelView5 .Iso.sec m = refl
    modelView5 .Iso.ret m = refl

    abstract
      unique5 : isContr Model5
      unique5 = isOfHLevelRetractFromIso 0 modelView5
        (isContrΣ unique4 λ m → isContrΠ λ p → isContrΠ λ r →
          Op.Solid.operatorsContractible (LocalDomain4.equivalence p)
            (S.const4 (S.Below p) {X = X}) (localBoundary4 m p))

    localField5 : (m : Model5) (p : C) (r : rank p ≡ 4)
      (boundary : E.Env4 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv4 p s) →
      Σ X (λ y → readEnv4 (previous5 m) (S.Below p) boundary
        ≡ S.const4 (S.Below p) {X = X} y)
    localField5 m p r boundary s path = fst (choose5 m p r) (s , boundary , path)

    localPoint5 : (m : Model5) (p : C) (r : rank p ≡ 4)
      (boundary : E.Env4 (S.Below p)) (s : Sec (T p))
      (path : boundary ≡ E.localEnv4 p s) →
      fst (localField5 m p r boundary s path) ≡ fst (fst (choose5 m p r) (s , boundary , path))
    localPoint5 m p r boundary s path = refl

    module CellNormalization5 (m : Model5) (p : C) (r : rank p ≡ 4) =
      Normalization.Construction (LocalDomain4.unit p)
        (S.const4 (S.Below p) {X = X}) (localBoundary4 (previous5 m) p)
        (choose5 m p r)

    keepCell5 : (m : Model5) (p : C) (r : rank p ≡ 4) (x : X) →
      CellNormalization5.Normal m p r x
    keepCell5 m p r x = CellNormalization5.normal m p r x

    readEnv5 : Model5 → (U : S.Region) → E.Env5 U → S.Cochain5 U X
    readEnv5 m U e = S.cochain5 (readEnv4 (previous5 m) U (E.lowerEnv5 e))
      λ p r u → localField5 m p r
        (E.restrictEnv4 (S.includeFaces u) (E.lowerEnv5 e))
        (E.at5 e p (u p (ident p))) (E.pathEnv5 e p r u)

    keepEnv5 : (m : Model5) (U : S.Region) (x : X) →
      S.const5 U {X = X} x ≡ readEnv5 m U (E.constEnv5 U x)
    keepEnv5 m U x i = S.cochain5 (keepEnv4 (previous5 m) U x i)
      λ p r u → keepCell5 m p r x i

    readEnvPair5 : Model5 → (U : S.Region) →
      NormalizedMap (E.constEnv5 U) (S.const5 U {X = X})
    readEnvPair5 m U = readEnv5 m U , keepEnv5 m U

    sourceEnv5 : (m : Model5) {U V : S.Region} (j : E.P.Include U V) (e : E.Env5 V) →
      S.res5 j {X = X} (readEnv5 m V e) ≡ readEnv5 m U (E.restrictEnv5 j e)
    sourceEnv5 m j e = refl

    readPair5 : Model5 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const5 U {X = X})
    readPair5 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv5 U) (S.const5 U {X = X})
      (E.canonicalPair5 U V propV image) (readEnvPair5 m U)

    read5 : Model5 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain5 U X
    read5 m U V propV image = fst (readPair5 m U V propV image)

    keep5 : (m : Model5) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const5 U {X = X} x ≡ read5 m U V propV image (Target.const9 V {X = X} x)
    keep5 m U V propV image = snd (readPair5 m U V propV image)

    module AmbientComparison5 (m : Model5) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv5 U) (S.const5 U {X = X})
        (E.canonicalPair5 U V propV image)
        (E.canonicalPair5 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient5 U {V = V} {W = W} propV propW j image)
        (readEnvPair5 m U)
    open AmbientComparison5 public using () renaming (comparison to ambientPair5)

    sourceEnvPair5 : (m : Model5) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv5 V) (S.const5 V {X = X})
        (S.res5 j {X = X}) (readEnvPair5 m V)
      ≡ strictPrecomposeNormalized (E.constEnv5 V) (E.restrictEnv5 j)
        (S.const5 U {X = X}) (readEnvPair5 m U)
    sourceEnvPair5 m j = refl

    sourceEnvComposition5 : (m : Model5) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv5 V) (S.const5 V {X = X})
        (S.res5 {U = U} {V = V} j {X = X}) (readEnvPair5 m V)
      ≡ composeNormalized (E.constEnv5 V) (E.constEnv5 U) (S.const5 U {X = X})
          (E.restrictPair5 {U = U} {V = V} j) (readEnvPair5 m U)
    sourceEnvComposition5 m {U = U} {V = V} j i =
      (λ e → readEnv5 m U (E.restrictEnv5 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv5 m U x) i)

    module SourceComparison5 (m : Model5) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env5 V} {U = E.Env5 U}
        {B = S.Cochain5 V X} {D = S.Cochain5 U X}
        (Target.const9 W {X = X})
        (E.constEnv5 V) (E.constEnv5 U) (S.const5 V {X = X})
        (S.res5 {U = U} {V = V} j {X = X})
        (E.canonicalPair5 V W propW image)
        (E.canonicalPair5 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair5 {U = U} {V = V} j)
        (E.canonicalSource5 {U = U} {V = V} j W propW image)
        (readEnvPair5 m V) (readEnvPair5 m U)
        (sourceEnvComposition5 m {U = U} {V = V} j)
    open SourceComparison5 public using ()
      renaming (comparison to sourcePair5; value to source5)

    readerPrefix5 : (m : Model5) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower5 (read5 m U V propV image s)
      ≡ read4 (previous5 m) U V propV image s
    readerPrefix5 m U V propV image s =
      cong (readEnv4 (previous5 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix5 U V propV image))

    prefixEnvPair5 : (m : Model5) (U : S.Region) →
      postcomposeNormalized (E.constEnv5 U) (S.const5 U {X = X})
        S.lower5 (readEnvPair5 m U)
      ≡ strictPrecomposeNormalized (E.constEnv5 U) E.lowerEnv5
        (S.const4 U {X = X}) (readEnvPair4 (previous5 m) U)
    prefixEnvPair5 m U = refl

    prefixPair5 : (m : Model5) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const5 U {X = X})
        S.lower5 (readPair5 m U V propV image)
      ≡ readPair4 (previous5 m) U V propV image
    prefixPair5 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv5 U) (S.const5 U {X = X}) E.lowerEnv5 S.lower5
        (E.canonicalPair5 U V propV image)
        (E.canonicalPair4 U V propV image)
        (E.canonicalPrefix5 U V propV image)
        (readEnvPair5 m U) (readEnvPair4 (previous5 m) U) (prefixEnvPair5 m U)
