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
      using (unit; Model13; unique13; readEnv13; keepEnv13; readEnvPair13; readPair13; read13)
    open Prior public

    localEnvironmentPair13 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv13 (S.Below p))
    localEnvironmentPair13 p = LocalPresentation.leftPair (S.Below p) (T p)
      (E.P.canonicalTotal13 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    localStep13 : Domains.LocalStepData C X
    localStep13 = record
      { Previous = Model13
      ; previousContractible = unique13
      ; Section = λ p → Sec (T p)
      ; Environment = λ p → E.Env13 (S.Below p)
      ; Boundary = λ p → S.Cochain13 (S.Below p) X
      ; sectionUnit = unit
      ; environmentConstant = λ p → E.constEnv13 (S.Below p)
      ; boundaryConstant = λ p → S.const13 (S.Below p) {X = X}
      ; localPair = localEnvironmentPair13
      ; reader = λ m p → readEnvPair13 m (S.Below p)
      }

    module Stage14 = Domains.Extension rank 13 localStep13
    module LocalDomain13 = Stage14.LocalDomain
    module CellNormalization14 = Stage14.CellNormalization
    open Stage14 public using () renaming
      ( localBoundary to localBoundary13
      ; Choices to Choices13
      ; Model to Model14
      ; model to model14
      ; previous to previous14
      ; choose to choose14
      ; modelView to modelView14
      ; unique to unique14
      ; localField to localField14
      ; localPoint to localPoint14
      ; keepCell to keepCell14
      )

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
