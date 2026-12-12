{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Carriers.Induction.CarrierEvaluationRestriction15to9 where

-- Restrict the actual rank15 reader and retain its first nine layers.
-- This is a comparison of complete normalized maps, derived from the
-- checked source law and each of the six complete prefix laws.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedSourceComposition using (postcomposeNormalized)
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation9 as Reader9
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation10 as Reader10
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation11 as Reader11
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation12 as Reader12
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation13 as Reader13
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation14 as Reader14
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation15 as Reader
import Hopf.Carriers.Induction.CarrierRestrictionData15 as Programs
import Hopf.Cochains.BoundedCochains as Cochains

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

  module S = Cochains.Construction C pr le weak rank
    using (Region; Cochain9; const9; Cochain10; const10; lower10;
      Cochain11; const11; lower11; Cochain12; const12; lower12;
      Cochain13; const13; lower13; Cochain14; const14; lower14;
      Cochain15; const15; lower15; res15)
  module Target = Cochains.Construction D tf tl tw dim using (Cochain9; const9)
  module P = Programs.Construction C D pr le weak rank ident T propT inside
    using (Ambient; Image; Include; restrictImage)

  drop10 : {U : S.Region} → S.Cochain10 U X → S.Cochain9 U X
  drop10 = S.lower10
  drop11 : {U : S.Region} → S.Cochain11 U X → S.Cochain9 U X
  drop11 {U = U} s = drop10 {U = U} (S.lower11 s)
  drop12 : {U : S.Region} → S.Cochain12 U X → S.Cochain9 U X
  drop12 {U = U} s = drop11 {U = U} (S.lower12 s)
  drop13 : {U : S.Region} → S.Cochain13 U X → S.Cochain9 U X
  drop13 {U = U} s = drop12 {U = U} (S.lower13 s)
  drop14 : {U : S.Region} → S.Cochain14 U X → S.Cochain9 U X
  drop14 {U = U} s = drop13 {U = U} (S.lower14 s)
  drop15 : {U : S.Region} → S.Cochain15 U X → S.Cochain9 U X
  drop15 {U = U} s = drop14 {U = U} (S.lower15 s)

  module Solid (solid : (p : C) → isEquiv (Target.const9 (T p) {X = X})) where
    module R where
      open Reader9.Construction.Solid C D pr le weak rank ident tf tl tw dim
        T propT inside X solid public
        using (Model9; readPair9)
      open Reader10.Construction.Solid C D pr le weak rank ident tf tl tw dim
        T propT inside X solid public
        using (Model10; previous10; readPair10; prefixPair10)
      open Reader11.Construction.Solid C D pr le weak rank ident tf tl tw dim
        T propT inside X solid public
        using (Model11; previous11; readPair11; prefixPair11)
      open Reader12.Construction.Solid C D pr le weak rank ident tf tl tw dim
        T propT inside X solid public
        using (Model12; previous12; readPair12; prefixPair12)
      open Reader13.Construction.Solid C D pr le weak rank ident tf tl tw dim
        T propT inside X solid public
        using (Model13; previous13; readPair13; prefixPair13)
      open Reader14.Construction.Solid C D pr le weak rank ident tf tl tw dim
        T propT inside X solid public
        using (Model14; previous14; readPair14; prefixPair14)
      open Reader.Construction.Solid C D pr le weak rank ident tf tl tw dim
        T propT inside X solid public
        using (Model15; previous15; readPair15; prefixPair15; sourcePair15)
    model14 : R.Model15 → R.Model14
    model14 m = R.previous15 m
    model13 : R.Model15 → R.Model13
    model13 m = R.previous14 (model14 m)
    model12 : R.Model15 → R.Model12
    model12 m = R.previous13 (model13 m)
    model11 : R.Model15 → R.Model11
    model11 m = R.previous12 (model12 m)
    model10 : R.Model15 → R.Model10
    model10 m = R.previous11 (model11 m)
    model9 : R.Model15 → R.Model9
    model9 m = R.previous10 (model10 m)

    prefix10to9 : (m : R.Model10) (U : S.Region) (V : P.Ambient)
      (propV : (d : D) → isProp (V d)) (image : P.Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const10 U {X = X})
        (drop10 {U = U}) (R.readPair10 m U V propV image)
      ≡ R.readPair9 (R.previous10 m) U V propV image
    prefix10to9 m U V propV image = R.prefixPair10 m U V propV image

    prefix11to9 : (m : R.Model11) (U : S.Region) (V : P.Ambient)
      (propV : (d : D) → isProp (V d)) (image : P.Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const11 U {X = X})
        (drop11 {U = U}) (R.readPair11 m U V propV image)
      ≡ R.readPair9 (R.previous10 (R.previous11 m)) U V propV image
    prefix11to9 m U V propV image =
      cong (postcomposeNormalized (Target.const9 V {X = X})
        (S.const10 U {X = X}) (drop10 {U = U}))
        (R.prefixPair11 m U V propV image)
      ∙ prefix10to9 (R.previous11 m) U V propV image

    prefix12to9 : (m : R.Model12) (U : S.Region) (V : P.Ambient)
      (propV : (d : D) → isProp (V d)) (image : P.Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const12 U {X = X})
        (drop12 {U = U}) (R.readPair12 m U V propV image)
      ≡ R.readPair9 (R.previous10 (R.previous11 (R.previous12 m))) U V propV image
    prefix12to9 m U V propV image =
      cong (postcomposeNormalized (Target.const9 V {X = X})
        (S.const11 U {X = X}) (drop11 {U = U}))
        (R.prefixPair12 m U V propV image)
      ∙ prefix11to9 (R.previous12 m) U V propV image

    prefix13to9 : (m : R.Model13) (U : S.Region) (V : P.Ambient)
      (propV : (d : D) → isProp (V d)) (image : P.Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const13 U {X = X})
        (drop13 {U = U}) (R.readPair13 m U V propV image)
      ≡ R.readPair9 (R.previous10 (R.previous11 (R.previous12 (R.previous13 m)))) U V propV image
    prefix13to9 m U V propV image =
      cong (postcomposeNormalized (Target.const9 V {X = X})
        (S.const12 U {X = X}) (drop12 {U = U}))
        (R.prefixPair13 m U V propV image)
      ∙ prefix12to9 (R.previous13 m) U V propV image

    prefix14to9 : (m : R.Model14) (U : S.Region) (V : P.Ambient)
      (propV : (d : D) → isProp (V d)) (image : P.Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const14 U {X = X})
        (drop14 {U = U}) (R.readPair14 m U V propV image)
      ≡ R.readPair9 (R.previous10 (R.previous11 (R.previous12 (R.previous13 (R.previous14 m))))) U V propV image
    prefix14to9 m U V propV image =
      cong (postcomposeNormalized (Target.const9 V {X = X})
        (S.const13 U {X = X}) (drop13 {U = U}))
        (R.prefixPair14 m U V propV image)
      ∙ prefix13to9 (R.previous14 m) U V propV image

    prefix15to9 : (m : R.Model15) (U : S.Region) (V : P.Ambient)
      (propV : (d : D) → isProp (V d)) (image : P.Image U V) →
      postcomposeNormalized (Target.const9 V {X = X}) (S.const15 U {X = X})
        (drop15 {U = U}) (R.readPair15 m U V propV image)
      ≡ R.readPair9 (R.previous10 (R.previous11 (R.previous12 (R.previous13 (R.previous14 (R.previous15 m)))))) U V propV image
    prefix15to9 m U V propV image =
      cong (postcomposeNormalized (Target.const9 V {X = X})
        (S.const14 U {X = X}) (drop14 {U = U}))
        (R.prefixPair15 m U V propV image)
      ∙ prefix14to9 (R.previous15 m) U V propV image

    restrictDropPair : (m : R.Model15) {U V : S.Region} (j : P.Include U V)
      (W : P.Ambient) (propW : (d : D) → isProp (W d)) (image : P.Image V W) →
      postcomposeNormalized (Target.const9 W {X = X}) (S.const15 V {X = X})
        (λ s → drop15 {U = U} (S.res15 {U = U} {V = V} j s))
        (R.readPair15 m V W propW image)
      ≡ R.readPair9 (model9 m) U W propW
        (P.restrictImage {U = U} {V = V} {W = W} j image)
    restrictDropPair m {U = U} {V = V} j W propW image =
      cong (postcomposeNormalized (Target.const9 W {X = X})
        (S.const15 U {X = X}) (drop15 {U = U}))
        (R.sourcePair15 m {U = U} {V = V} j W propW image)
      ∙ prefix15to9 m U W propW (P.restrictImage {U = U} {V = V} {W = W} j image)
