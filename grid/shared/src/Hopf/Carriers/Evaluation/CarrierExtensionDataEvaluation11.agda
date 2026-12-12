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
      using (unit; Model10; unique10; readEnv10; keepEnv10; readEnvPair10; readPair10; read10)
    open Prior public

    localEnvironmentPair10 : (p : C) →
      NormalizedMap (Target.const9 (T p) {X = X}) (E.constEnv10 (S.Below p))
    localEnvironmentPair10 p = E.makePair10 (S.Below p) (T p)
      (E.P.canonicalTotal10 (S.Below p) (T p) (propT p) (E.P.insideImage p))

    localStep10 : Domains.LocalStepData C X
    localStep10 = record
      { Previous = Model10
      ; previousContractible = unique10
      ; Section = λ p → Sec (T p)
      ; Environment = λ p → E.Env10 (S.Below p)
      ; Boundary = λ p → S.Cochain10 (S.Below p) X
      ; sectionUnit = unit
      ; environmentConstant = λ p → E.constEnv10 (S.Below p)
      ; boundaryConstant = λ p → S.const10 (S.Below p) {X = X}
      ; localPair = localEnvironmentPair10
      ; reader = λ m p → readEnvPair10 m (S.Below p)
      }

    module Stage11 = Domains.Extension rank 10 localStep10
    module LocalDomain10 = Stage11.LocalDomain
    module CellNormalization11 = Stage11.CellNormalization
    open Stage11 public using () renaming
      ( localBoundary to localBoundary10
      ; Choices to Choices10
      ; Model to Model11
      ; model to model11
      ; previous to previous11
      ; choose to choose11
      ; modelView to modelView11
      ; unique to unique11
      ; localField to localField11
      ; localPoint to localPoint11
      ; keepCell to keepCell11
      )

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
