{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.UnitSections4 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat.Order using (_<_)
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide; left; right)
import Hopf.Carriers.FiniteGridCarrier as Finite
import Hopf.Carriers.FiniteGridCarrierGeometry as Geometry
import Hopf.Carriers.UnitRefinementCarrier as Walls
import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation9 as Reader
import Hopf.Carriers.RankBounded.CanonicalEvaluation4 as Native
import Hopf.Carriers.RankBounded.CarrierRefinement4 as Refine
import Hopf.Spheres.PairGridSwapCarrierEvaluation9 as Swap
import Hopf.Spheres.ProductAxisEvaluation as Axis
import Hopf.Geometry.GridUnitAxisRank as AxisRank

module Construction (a : AlgebraCase) (algebra : Finite.At.Data a) (X : Type₀) where
  module P = Axis.Construction a algebra X
  module D = P.D
  module A = P.A
  module G = Geometry.Construction a algebra
  module C = P.C
  module W = Swap.Construction a X 4
  V = A.AxisBoundary left
  propV = A.axis-boundary-prop left

  abstract
    baseEvaluation : W.BaseEvaluationData
    baseEvaluation ident T propT inside solid model U V' propV' image inclusion faces bound =
      Native.Construction.Solid.At.native D.AmbientInput D.AmbientProper D.AmbientFace
        D.ambient-weaken D.ambient-rank ident T propT inside X solid
        model U V' propV' image inclusion faces bound

  module Side (side : UnitSide) (bound : (p : D.AmbientInput) → A.AxisBoundary side p → D.ambient-rank p < 4) where
    module U = P.At side
    module K = Walls.Construction a algebra side
    module R = Reader.Construction.Solid D.AmbientInput D.AmbientInput
      D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank D.ambient-face-refl
      D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank K.K K.propK K.insideK X (K.Target.solid X)
    module Q = Refine.Construction D.AmbientInput D.AmbientInput
      D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank D.ambient-face-refl
      D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank G.T K.K G.propT K.propK
      G.inside K.insideK K.refinement X
    n = fst R.unique9
    module H = Q.Solid.At (G.Target.solid X) (K.Target.solid X) P.m9 n U.U V propV K.image bound

    abstract
      asWall : (s : P.F.TargetSection) → U.axis s ≡ R.read9 n U.U V propV K.image s
      asWall s = U.axisReader s
        ∙ cong (λ im → P.R.read9 P.m9 U.U V propV im s)
            (funExt λ p → funExt λ u → funExt λ q → funExt λ t → propV q _ _)
        ∙ cong (λ pair → fst pair s) H.comparison

  module Left (bound : (p : D.AmbientInput) → V p → D.ambient-rank p < 4) where
    module L = Side left bound
    abstract
      readback : (s : P.F.TargetSection) → P.At.axis left s ≡ s
      readback s = L.asWall s ∙ cong (λ pair → fst pair s)
        (baseEvaluation D.ambient-face-refl L.K.K L.K.propK L.K.insideK (L.K.Target.solid X)
          L.n V V propV L.K.image (λ p u → u) (λ p u → L.K.selectedFaces p (fst u)) bound)

  module Right (sourceBound : (p : D.AmbientInput) → A.AxisBoundary right p → D.ambient-rank p < 4)
    (targetBound : (p : D.AmbientInput) → V p → D.ambient-rank p < 4) where
    module R = Side right sourceBound
    abstract
      readback : (s : P.F.TargetSection) → P.At.axis right s ≡ fst (W.actualReference V) s
      readback s = R.asWall s ∙ cong (λ pair → fst pair s)
        (W.readback baseEvaluation D.ambient-face-refl R.K.K R.K.propK R.K.insideK (R.K.Target.solid X)
          R.n V V propV R.K.image (λ p u → u) (λ p u → R.K.selectedFaces p (fst u)) targetBound)

module Quaternionic (X : Type₀) where
  module B = AxisRank.Construction quaternionic
  module U = Construction quaternionic (Finite.At.concrete quaternionic) X
  open U.Left (B.axis-boundary-rank left) public using () renaming (readback to leftSection)
  open U.Right (B.axis-boundary-rank right) (B.axis-boundary-rank left) public using () renaming (readback to rightSection)
