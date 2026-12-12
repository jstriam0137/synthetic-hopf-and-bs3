{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.ProductAxisEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide; left)
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Geometry.GridUnitPrincipalCarriers as Axes
import Hopf.Carriers.FiniteGridCarrier as Finite
import Hopf.Cochains.UniformGridMultiplication as Factory
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation9 as Reader
import Hopf.Carriers.Induction.CarrierEvaluationRestriction15to9 as Restrict

module Construction (a : AlgebraCase) (algebra : Finite.At.Data a) (X : Type₀) where
  module F = Factory.Carrier a algebra X
  module D = F.D
  module G = F.G
  module A = Axes.Construction a
  module C = Cochains.Construction D.AmbientInput D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank
  module R = Reader.Construction.Solid D.AmbientInput D.AmbientInput
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank D.ambient-face-refl
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank G.T G.propT G.inside X F.solid
    using (Model9; read9)
  module Cut = Restrict.Construction D.AmbientInput D.AmbientInput
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank D.ambient-face-refl
    D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank G.T G.propT G.inside X
  module Law = Cut.Solid F.solid
  m9 = Law.model9 F.model

  module At (side : UnitSide) where
    U = A.AxisBoundary side
    V = F.targetRegion
    j = A.axis-in-product-boundary side
    propV = A.axis-boundary-prop left
    im : (p : D.AmbientInput) → U p → (z : D.AmbientInput) → G.T p z → V z
    im p u = G.image p (j p u)

    drop15 : C.Cochain15 U X → C.Cochain9 U X
    drop15 = Cut.drop15 {U = U}
    axis : F.TargetSection → C.Cochain9 U X
    axis s = drop15 (C.res15 j (F.sectionReader s))

    abstract
      axisReader : (s : F.TargetSection) → axis s ≡ R.read9 m9 U V propV im s
      axisReader s = cong (λ pair → fst pair s)
        (Law.restrictDropPair F.model {U = U} {V = D.ValidInput} j V propV G.image)
