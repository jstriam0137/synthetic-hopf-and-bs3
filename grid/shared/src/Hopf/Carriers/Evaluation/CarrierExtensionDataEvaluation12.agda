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
      using (unit; Model11; unique11; readEnv11; keepEnv11; readEnvPair11; readPair11; read11)
    open Prior public

    localEnvironmentPair11 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv11 (S.Below p))
    localEnvironmentPair11 p = E.makePair11 (S.Below p) (T p)
      (E.P.canonicalTotal11 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    localStep11 : Domains.LocalStepData C X
    localStep11 = record
      { Previous = Model11
      ; previousContractible = unique11
      ; Section = λ p → Sec (T p)
      ; Environment = λ p → E.Env11 (S.Below p)
      ; Boundary = λ p → S.Cochain11 (S.Below p) X
      ; sectionUnit = unit
      ; environmentConstant = λ p → E.constEnv11 (S.Below p)
      ; boundaryConstant = λ p → S.const11 (S.Below p) {X = X}
      ; localPair = localEnvironmentPair11
      ; reader = λ m p → readEnvPair11 m (S.Below p)
      }

    module Stage12 = Domains.Extension rank 11 localStep11
    module LocalDomain11 = Stage12.LocalDomain
    module CellNormalization12 = Stage12.CellNormalization
    open Stage12 public using () renaming
      ( localBoundary to localBoundary11
      ; Choices to Choices11
      ; Model to Model12
      ; model to model12
      ; previous to previous12
      ; choose to choose12
      ; modelView to modelView12
      ; unique to unique12
      ; localField to localField12
      ; localPoint to localPoint12
      ; keepCell to keepCell12
      )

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
