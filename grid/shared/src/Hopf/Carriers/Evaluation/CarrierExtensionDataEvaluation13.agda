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
      using (unit; Model12; unique12; readEnv12; keepEnv12; readEnvPair12; readPair12; read12)
    open Prior public

    localEnvironmentPair12 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv12 (S.Below p))
    localEnvironmentPair12 p = E.makePair12 (S.Below p) (T p)
      (E.P.canonicalTotal12 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    localStep12 : Domains.LocalStepData C X
    localStep12 = record
      { Previous = Model12
      ; previousContractible = unique12
      ; Section = λ p → Sec (T p)
      ; Environment = λ p → E.Env12 (S.Below p)
      ; Boundary = λ p → S.Cochain12 (S.Below p) X
      ; sectionUnit = unit
      ; environmentConstant = λ p → E.constEnv12 (S.Below p)
      ; boundaryConstant = λ p → S.const12 (S.Below p) {X = X}
      ; localPair = localEnvironmentPair12
      ; reader = λ m p → readEnvPair12 m (S.Below p)
      }

    module Stage13 = Domains.Extension rank 12 localStep12
    module LocalDomain12 = Stage13.LocalDomain
    module CellNormalization13 = Stage13.CellNormalization
    open Stage13 public using () renaming
      ( localBoundary to localBoundary12
      ; Choices to Choices12
      ; Model to Model13
      ; model to model13
      ; previous to previous13
      ; choose to choose13
      ; modelView to modelView13
      ; unique to unique13
      ; localField to localField13
      ; localPoint to localPoint13
      ; keepCell to keepCell13
      )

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
