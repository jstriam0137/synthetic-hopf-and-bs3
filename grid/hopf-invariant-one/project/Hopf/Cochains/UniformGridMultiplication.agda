{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.UniformGridMultiplication where

-- The common finite-table factory. All carriers, box contractions and
-- sphere charts are constructed here; they are not fields of the input.
-- The output lives on the literal left unit axis in the product grid.
-- Unit equivalences and the H-space normalization are separate consumers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Sigma using (_×_)
open import Hopf.Spheres.Index
open import Hopf.Foundations.NormalizedMaps using (NormalizedMap)
open import Hopf.Geometry.GridUnitPrincipalCarriers using (left)
import Hopf.Geometry.GridMultiplicationData as Finite
import Hopf.Geometry.GridUnitPrincipalCarriers as Axes
import Hopf.Cochains.UniformProductChart15 as Charts
import Hopf.Carriers.FiniteGridCarrier as Input
import Hopf.Carriers.FiniteGridCarrierGeometry as Geometry
import Hopf.Geometry.GridUnitAxisIdentitySection9 as Identities
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation15 as Reader

module Carrier (a : AlgebraCase) (algebra : Input.At.Data a) (X : Type₀) where
  module D = Finite.Construction a
    using (AmbientInput; AmbientProper; AmbientFace; ambient-weaken;
      ambient-rank; ambient-face-refl; ValidInput)
  module A = Axes.Construction a using (AxisBoundary; axis-boundary-prop)
  module G = Geometry.Construction a algebra
    using (T; propT; inside; image; module Target)

  targetRegion : D.AmbientInput → Type₀
  targetRegion = A.AxisBoundary left

  module R = Reader.Construction D.AmbientInput D.AmbientInput
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank D.ambient-face-refl
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank
    G.T G.propT G.inside X
    using (module S; module Target)
  module Source = R.S
  module Target = R.Target

  solid : (p : D.AmbientInput) → isEquiv (Target.const9 (G.T p) {X = X})
  solid = G.Target.solid X

  module C = Reader.Construction.Solid D.AmbientInput D.AmbientInput
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank D.ambient-face-refl
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank
    G.T G.propT G.inside X solid
    using (Model15; unique15; readPair15)

  model : C.Model15
  model = fst C.unique15

  normalizedReader : NormalizedMap
    (Target.const9 targetRegion {X = X}) (Source.const15 D.ValidInput {X = X})
  normalizedReader = C.readPair15 model D.ValidInput targetRegion
    (A.axis-boundary-prop left) G.image

  TargetSection : Type₀
  TargetSection = Target.Cochain9 targetRegion X

  sectionReader : TargetSection → Charts.Sections.SourceSection a X
  sectionReader = fst normalizedReader

  constantLaw : (x : X) → Charts.Sections.sourceConstant a x
    ≡ sectionReader (Target.const9 targetRegion x)
  constantLaw = snd normalizedReader

module Construction (a : AlgebraCase) (algebra : Input.At.Data a) where
  module C = Carrier a algebra (Sphere a)
  module T = Identities.Construction a left using (identitySection)

  identitySection : C.TargetSection
  identitySection = T.identitySection

  carriedSection : Charts.Sections.SourceSection a (Sphere a)
  carriedSection = C.sectionReader identitySection

  product : Sphere a × Sphere a → Sphere a
  product = invEq (Charts.pairChart a (Sphere a)) carriedSection

  multiply : Sphere a → Sphere a → Sphere a
  multiply x y = product (x , y)

  carriedReadback : equivFun (Charts.pairChart a (Sphere a)) product ≡ carriedSection
  carriedReadback = secEq (Charts.pairChart a (Sphere a)) carriedSection

  multiplicationFormula : (x y : Sphere a) →
    multiply x y ≡ invEq (Charts.pairChart a (Sphere a))
      (C.sectionReader T.identitySection) (x , y)
  multiplicationFormula x y = refl

module Concrete (a : AlgebraCase) = Construction a (Input.At.concrete a)
