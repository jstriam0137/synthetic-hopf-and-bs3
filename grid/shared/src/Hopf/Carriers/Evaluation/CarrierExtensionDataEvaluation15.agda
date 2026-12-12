{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation15 where

-- Stage 15. The preceding local fields are in a separate module, so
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
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation14 as Previous
import Hopf.Carriers.Induction.CarrierExtensionData15 as Environments
import Hopf.Carriers.Induction.CarrierExtensionDataPresentation14 as Presentation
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
  module S = Core.Construction C pr le weak rank using (Region; Below; includeFaces; Cochain14; const14; res14; Cochain15; const15; res15; cochain15; lower15)
  module Target = E.Target
  module LocalPresentation = Presentation.Construction C D pr le weak rank ident tf tl tw dim
    T propT inside X using (leftPair)
  open E public using (Sec; Image; Inc)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module Prior = Previous.Construction.Solid C D pr le weak rank ident tf tl tw dim T propT inside X solid
      using (unit; Model14; unique14; readEnv14; keepEnv14; readEnvPair14; readPair14; read14)
    open Prior public

    localEnvironmentPair14 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv14 (S.Below p))
    localEnvironmentPair14 p = LocalPresentation.leftPair (S.Below p) (T p)
      (E.P.canonicalTotal14 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    localStep14 : Domains.LocalStepData C X
    localStep14 = record
      { Previous = Model14
      ; previousContractible = unique14
      ; Section = λ p → Sec (T p)
      ; Environment = λ p → E.Env14 (S.Below p)
      ; Boundary = λ p → S.Cochain14 (S.Below p) X
      ; sectionUnit = unit
      ; environmentConstant = λ p → E.constEnv14 (S.Below p)
      ; boundaryConstant = λ p → S.const14 (S.Below p) {X = X}
      ; localPair = localEnvironmentPair14
      ; reader = λ m p → readEnvPair14 m (S.Below p)
      }

    module Stage15 = Domains.Extension rank 14 localStep14
    module LocalDomain14 = Stage15.LocalDomain
    module CellNormalization15 = Stage15.CellNormalization
    open Stage15 public using () renaming
      ( localBoundary to localBoundary14
      ; Choices to Choices14
      ; Model to Model15
      ; model to model15
      ; previous to previous15
      ; choose to choose15
      ; modelView to modelView15
      ; unique to unique15
      ; localField to localField15
      ; localPoint to localPoint15
      ; keepCell to keepCell15
      )

    readEnv15 : Model15 → (U : S.Region) → E.Env15 U → S.Cochain15 U X
    readEnv15 m U e = S.cochain15 (readEnv14 (previous15 m) U (E.lowerEnv15 e))
      λ p r u → localField15 m p r
        (E.restrictEnv14 (S.includeFaces u) (E.lowerEnv15 e))
        (E.at15 e p (u p (ident p))) (E.pathEnv15 e p r u)

    keepEnv15 : (m : Model15) (U : S.Region) (x : X) →
      S.const15 U {X = X} x ≡ readEnv15 m U (E.constEnv15 U x)
    keepEnv15 m U x i = S.cochain15 (keepEnv14 (previous15 m) U x i)
      λ p r u → keepCell15 m p r x i

    readEnvPair15 : Model15 → (U : S.Region) →
      NormalizedMap (E.constEnv15 U) (S.const15 U {X = X})
    readEnvPair15 m U = readEnv15 m U , keepEnv15 m U

    sourceEnv15 : (m : Model15) {U V : S.Region} (j : E.P.Include U V) (e : E.Env15 V) →
      S.res15 j {X = X} (readEnv15 m V e) ≡ readEnv15 m U (E.restrictEnv15 j e)
    sourceEnv15 m j e = refl

    readPair15 : Model15 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V
      → NormalizedMap (Target.const9 V {X = X}) (S.const15 U {X = X})
    readPair15 m U V propV image = composeNormalized
      (Target.const9 V {X = X}) (E.constEnv15 U) (S.const15 U {X = X})
      (E.canonicalPair15 U V propV image) (readEnvPair15 m U)

    read15 : Model15 → (U : S.Region) (V : E.Ambient)
      → ((d : D) → isProp (V d)) → Image U V → Sec V → S.Cochain15 U X
    read15 m U V propV image = fst (readPair15 m U V propV image)

    keep15 : (m : Model15) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (x : X) →
      S.const15 U {X = X} x ≡ read15 m U V propV image (Target.const9 V {X = X} x)
    keep15 m U V propV image = snd (readPair15 m U V propV image)

    module AmbientComparison15 (m : Model15) (U : S.Region) {V W : E.Ambient}
      (propV : (d : D) → isProp (V d)) (propW : (d : D) → isProp (W d))
      (j : Inc V W) (image : Image U V) =
      AmbientComparison.Construction (Target.const9 W {X = X})
        (Target.res9 {U = V} {V = W} j {X = X})
        (E.constEnv15 U) (S.const15 U {X = X})
        (E.canonicalPair15 U V propV image)
        (E.canonicalPair15 U W propW (E.P.composeImage j image))
        (E.canonicalAmbient15 U {V = V} {W = W} propV propW j image)
        (readEnvPair15 m U)
    open AmbientComparison15 public using () renaming (comparison to ambientPair15)

    sourceEnvPair15 : (m : Model15) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv15 V) (S.const15 V {X = X})
        (S.res15 j {X = X}) (readEnvPair15 m V)
      ≡ strictPrecomposeNormalized (E.constEnv15 V) (E.restrictEnv15 j)
        (S.const15 U {X = X}) (readEnvPair15 m U)
    sourceEnvPair15 m j = refl

    sourceEnvComposition15 : (m : Model15) {U V : S.Region} (j : E.P.Include U V) →
      postcomposeNormalized (E.constEnv15 V) (S.const15 V {X = X})
        (S.res15 {U = U} {V = V} j {X = X}) (readEnvPair15 m V)
      ≡ composeNormalized (E.constEnv15 V) (E.constEnv15 U) (S.const15 U {X = X})
          (E.restrictPair15 {U = U} {V = V} j) (readEnvPair15 m U)
    sourceEnvComposition15 m {U = U} {V = V} j i =
      (λ e → readEnv15 m U (E.restrictEnv15 {U = U} {V = V} j e)) ,
      (λ x → rUnit (keepEnv15 m U x) i)

    module SourceComparison15 (m : Model15) {U V : S.Region} (j : E.P.Include U V)
      (W : E.Ambient) (propW : (d : D) → isProp (W d)) (image : Image V W) =
      SourceComparison.Construction
        {X = X} {S = Sec W} {T = E.Env15 V} {U = E.Env15 U}
        {B = S.Cochain15 V X} {D = S.Cochain15 U X}
        (Target.const9 W {X = X})
        (E.constEnv15 V) (E.constEnv15 U) (S.const15 V {X = X})
        (S.res15 {U = U} {V = V} j {X = X})
        (E.canonicalPair15 V W propW image)
        (E.canonicalPair15 U W propW (E.P.restrictImage {U = U} {V = V} {W = W} j image))
        (E.restrictPair15 {U = U} {V = V} j)
        (E.canonicalSource15 {U = U} {V = V} j W propW image)
        (readEnvPair15 m V) (readEnvPair15 m U)
        (sourceEnvComposition15 m {U = U} {V = V} j)
    open SourceComparison15 public using ()
      renaming (comparison to sourcePair15; value to source15)

    readerPrefix15 : (m : Model15) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) (s : Sec V) →
      S.lower15 (read15 m U V propV image s)
      ≡ read14 (previous15 m) U V propV image s
    readerPrefix15 m U V propV image s =
      cong (readEnv14 (previous15 m) U)
        (cong (λ pair → fst pair s) (E.canonicalPrefix15 U V propV image))

    prefixEnvPair15 : (m : Model15) (U : S.Region) →
      postcomposeNormalized (E.constEnv15 U) (S.const15 U {X = X})
        S.lower15 (readEnvPair15 m U)
      ≡ strictPrecomposeNormalized (E.constEnv15 U) E.lowerEnv15
        (S.const14 U {X = X}) (readEnvPair14 (previous15 m) U)
    prefixEnvPair15 m U = refl

    prefixPair15 : (m : Model15) (U : S.Region) (V : E.Ambient)
      (propV : (d : D) → isProp (V d)) (image : Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const15 U {X = X})
        S.lower15 (readPair15 m U V propV image)
      ≡ readPair14 (previous15 m) U V propV image
    prefixPair15 m U V propV image =
      sourceThroughEnvironment (Target.const9 V {X = X})
        (E.constEnv15 U) (S.const15 U {X = X}) E.lowerEnv15 S.lower15
        (E.canonicalPair15 U V propV image)
        (E.canonicalPair14 U V propV image)
        (E.canonicalPrefix15 U V propV image)
        (readEnvPair15 m U) (readEnvPair14 (previous15 m) U) (prefixEnvPair15 m U)
