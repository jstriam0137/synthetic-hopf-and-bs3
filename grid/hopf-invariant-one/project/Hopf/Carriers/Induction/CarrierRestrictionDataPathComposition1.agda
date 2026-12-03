{-# OPTIONS --safe --cubical #-}
module Hopf.Carriers.Induction.CarrierRestrictionDataPathComposition1 where

-- An environment contains actual carrier sections and actual paths among
-- their restrictions. It is not asserted to be a proposition.  Only the
-- combinatorial programs used to construct it have the hProp property.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Hopf.Foundations.NormalizedComparisonSquare
open import Cubical.Data.Nat using (ℕ)
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Foundations.NormalizedComposition using (composeNormalized)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Hopf.Carriers.Base.CarrierNaturality using (strictPrecomposeNormalized)
import Hopf.Carriers.Induction.CarrierExtensionData1 as Environments
import Hopf.Carriers.Induction.CarrierRestrictionData1 as Programs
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
  (X : Type ℓ)
  where

  module E = Environments.Construction C D pr le weak rank ident tf tl tw dim T propT inside X
  open E

  appendProgramPath1 : (U : Region) (V : Ambient)
    {left right : P.TotalProgram1 U V} (programPath : left ≡ right)
    {target : NormalizedMap (Target.const9 V {X = X}) (constEnv1 U)} →
    makePair1 U V right ≡ target → makePair1 U V left ≡ target
  appendProgramPath1 U V programPath comparison k =
    (λ s → (cong (λ program → makeEnv1 U V program s) programPath
      ∙ cong (λ pair → fst pair s) comparison) k) ,
    (λ x i → normalizedComparisonLeftUnit comparison x i k)

  abstract
    appendProgramPathCoherence1 : (U : Region) (V : Ambient)
      {left right : P.TotalProgram1 U V} (programPath : left ≡ right)
      {target : NormalizedMap (Target.const9 V {X = X}) (constEnv1 U)}
      (comparison : makePair1 U V right ≡ target) →
      appendProgramPath1 U V programPath comparison
      ≡ cong (makePair1 U V) programPath ∙ comparison
    appendProgramPathCoherence1 U V {left = left} programPath {target = target} comparison =
      J (λ right path →
          (target : NormalizedMap (Target.const9 V {X = X}) (constEnv1 U)) →
          (comparison : makePair1 U V right ≡ target) →
          appendProgramPath1 U V path comparison
          ≡ cong (makePair1 U V) path ∙ comparison)
        (λ target comparison → sym (leftUnitNormalizedPath comparison) ∙ lUnit comparison)
        programPath target comparison

  appendLocalProgramPath1 : (U : Region) (V W : Ambient) (inclusion : Inc W V)
    (localProgram : P.TotalProgram1 U W) {left : P.TotalProgram1 U V}
    (programPath : left ≡ P.mapTotal1 inclusion localProgram)
    {target : NormalizedMap (Target.const9 W {X = X}) (constEnv1 U)} →
    makePair1 U W localProgram ≡ target →
    makePair1 U V left ≡ strictPrecomposeNormalized
      (Target.const9 V {X = X}) (Target.res9 inclusion {X = X}) (constEnv1 U) target
  appendLocalProgramPath1 U V W inclusion localProgram programPath comparison k =
    (λ s → (cong (λ program → makeEnv1 U V program s) programPath
      ∙ cong (λ pair → fst pair (Target.res9 inclusion {X = X} s)) comparison) k) ,
    (λ x i → normalizedComparisonLeftUnit comparison x i k)

  abstract
    appendLocalProgramPathCoherence1 : (U : Region) (V W : Ambient) (inclusion : Inc W V)
      (localProgram : P.TotalProgram1 U W) {left : P.TotalProgram1 U V}
      (programPath : left ≡ P.mapTotal1 inclusion localProgram)
      {target : NormalizedMap (Target.const9 W {X = X}) (constEnv1 U)}
      (comparison : makePair1 U W localProgram ≡ target) →
      appendLocalProgramPath1 U V W inclusion localProgram programPath comparison
      ≡ cong (makePair1 U V) programPath
        ∙ cong (strictPrecomposeNormalized (Target.const9 V {X = X})
            (Target.res9 inclusion {X = X}) (constEnv1 U)) comparison
    appendLocalProgramPathCoherence1 U V W inclusion localProgram programPath comparison =
      J (λ left inverse →
          appendLocalProgramPath1 U V W inclusion localProgram (sym inverse) comparison
          ≡ cong (makePair1 U V) (sym inverse)
            ∙ cong (strictPrecomposeNormalized (Target.const9 V {X = X})
                (Target.res9 inclusion {X = X}) (constEnv1 U)) comparison)
        (sym (cong (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
            (Target.res9 inclusion {X = X}) (constEnv1 U))) (leftUnitNormalizedPath comparison))
         ∙ lUnit (cong (strictPrecomposeNormalized (Target.const9 V {X = X})
             (Target.res9 inclusion {X = X}) (constEnv1 U)) comparison))
        (sym programPath)
