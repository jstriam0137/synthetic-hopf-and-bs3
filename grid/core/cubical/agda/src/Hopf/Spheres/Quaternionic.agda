{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.Quaternionic where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊)
open import Hopf.Spheres.Index using (quaternionic; quaternionic⁺; Sphere)
import Hopf.Carriers.FiniteGridCarrier as Input
import Hopf.Homotopy.UniformGridTranslationsFromEvaluation as Trans
import Hopf.Spheres.PositiveHopf as Hopf

-- The two boundary sections are only needed at this rank.
private
  module Unit where
    open import Cubical.Foundations.Equiv
    open import Cubical.Data.Nat.Order using (_<_)
    open import Hopf.Spheres.Index
    open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide; left; right)
    import Hopf.Carriers.FiniteGridCarrierGeometry as Geometry
    import Hopf.Carriers.UnitRefinementCarrier as Walls
    import Hopf.Carriers.Evaluation.CarrierExtensionDataEvaluation9 as Reader
    import Hopf.Carriers.RankBounded.CanonicalEvaluation4 as Native
    import Hopf.Carriers.RankBounded.CarrierRefinement4 as Refine
    import Hopf.Spheres.PairGridSwapCarrierEvaluation9 as Swap
    import Hopf.Spheres.ProductAxisEvaluation as Axis
    import Hopf.Geometry.GridUnitAxisRank as AxisRank

    module Construction (a : AlgebraCase) (algebra : Input.At.Data a) (X : Type₀) where
      module P where
        module D = Axis.Construction.D a algebra X
          using (AmbientInput; AmbientProper; AmbientFace; ambient-weaken;
            ambient-rank; ambient-face-refl)
        module A = Axis.Construction.A a algebra X
          using (AxisBoundary; axis-boundary-prop)
        module F = Axis.Construction.F a algebra X using (TargetSection)
        module R = Axis.Construction.R a algebra X using (read9)
        m9 = Axis.Construction.m9 a algebra X
        module At (side : UnitSide) = Axis.Construction.At a algebra X side
          using (U; axis; axisReader)
      module D = P.D
      module A = P.A
      module G where
        open Geometry.Construction a algebra public using (T; propT; inside)
        module Target (Y : Type₀) = Geometry.Construction.Target a algebra Y using (solid)
      module W = Swap.Construction a X 4 using (BaseEvaluationData; actualReference; readback)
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
        module K where
          open Walls.Construction a algebra side public
            using (K; propK; insideK; refinement; image; selectedFaces)
          module Target (Y : Type₀) = Walls.Construction.Target a algebra side Y using (solid)
        module R = Reader.Construction.Solid D.AmbientInput D.AmbientInput
          D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank D.ambient-face-refl
          D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank K.K K.propK K.insideK X (K.Target.solid X)
          using (unique9; read9)
        n = fst R.unique9
        module H = Refine.Construction.Solid.At D.AmbientInput D.AmbientInput
          D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank D.ambient-face-refl
          D.AmbientProper D.AmbientFace D.ambient-weaken D.ambient-rank G.T K.K G.propT K.propK
          G.inside K.insideK K.refinement X
          (G.Target.solid X) (K.Target.solid X) P.m9 n U.U V propV K.image bound
          using (comparison)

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

    module Bounds = AxisRank.Construction quaternionic using (axis-boundary-rank)
    open Construction.Left quaternionic (Input.At.concrete quaternionic) (Sphere quaternionic)
      (Bounds.axis-boundary-rank left) public using () renaming (readback to leftSection)
    open Construction.Right quaternionic (Input.At.concrete quaternionic) (Sphere quaternionic)
      (Bounds.axis-boundary-rank right) (Bounds.axis-boundary-rank left)
      public using () renaming (readback to rightSection)

-- Keep just the point and the actual multiplication data in the
-- public translation argument. The comparison client uses both.
module T where
  open Trans.Construction quaternionic (Input.At.concrete quaternionic) public using (e)
  module M = Trans.Construction.M quaternionic (Input.At.concrete quaternionic)
    using (identitySection; multiply)

module Axes = Trans.Construction.WithReadbacks quaternionic (Input.At.concrete quaternionic)
  (Unit.leftSection T.M.identitySection) (Unit.rightSection T.M.identitySection)
  using (leftTranslation; rightTranslation)

module Endpoint = Hopf.Construction quaternionic⁺ T.e T.M.multiply Axes.leftTranslation Axes.rightTranslation
open Endpoint public using (hspace; multiply; family; totalEquiv; fiberChart; fibersMerely; northChart; southChart)

quaternionicHopf : S₊ 7 → S₊ 4
quaternionicHopf = Endpoint.projection
