{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.Octahedral.TopTests where

-- Top-degree tests for the literal octahedral double pushout.  The fourth
-- test displays its sole remaining lower-degree extension input explicitly.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout as P
import SyntheticGeometry.Cellular.SquareTopTests as Square
import SyntheticGeometry.Cellular.TopOrbitTests as Double
import SyntheticGeometry.Cellular.MayerVietorisNull as MV
import SyntheticGeometry.Cellular.CohomologyContraction as CC
import SyntheticGeometry.Cellular.DescendingTopClass as Descent
import SyntheticGeometry.Octahedral.ChamberMarks as Marks
import SyntheticGeometry.BS3.Octahedral.Frames as F
import SyntheticGeometry.BS3.Octahedral.FrameDimension as FrameDimension
import SyntheticGeometry.BS3.Octahedral.MarkedDimension as MarkedDimension
open import SyntheticGeometry.BS3.ProjectivePlane using (Plane)
open import SyntheticGeometry.BS3.PlaneDimension using (plane-dimension)

module Diagram (ℓC : Level) (l : F.Marks.OrbitOverlap → Plane) (j : F.Marks.Flags) where
  base : F.Marks.OrbitOverlap
  base = P.inl (F.Marks.flag-axis j)

  module Third = Square.Third {C = Marks.Common.Charts} {T = F.Frames}
    {U = F.Marks.Axial} {V = F.Marks.DiagonalFrames}
    fst fst (Marks.WithCharts.joint ℓC) Marks.charts-exist
    F.Marks.flag-axis F.Marks.flag-diagonal (λ _ → refl) using (third; projection)

  third-projection : Third.projection ≡ F.Marks.forget-marks
  third-projection = funExt λ
    { (P.inl (w , a)) → refl
    ; (P.inr (w , d)) → refl
    ; (P.push (w , a , d) i) → refl }

  null-third : (A : AbGroup ℓC)
    → MV.Tests.NullRestrictions l F.Marks.forget-marks base (EM A 3)
  null-third A = subst (λ r → MV.Tests.NullRestrictions l r base (EM A 3)) third-projection
    (Third.third (plane-dimension ℓC) l base A)

  module Outer = Double.DoublePushout F.Marks.flag-axis F.Marks.flag-diagonal j
    l F.Marks.forget-marks base MarkedDimension.axial-dimension MarkedDimension.diagonal-dimension
    (plane-dimension ℓC) FrameDimension.frame-dimension
    using (fifth-from-third-difference; fourth-from-third-extension)

  difference : (A : AbGroup ℓC) (z : EM A 5)
    → MV.Tests.LoopRestrictionsSurject F.Marks.flag-axis F.Marks.flag-diagonal j (z ≡ z)
  difference A z w k = PT.rec PT.squash₁
    (λ charts → Marks.WithCharts.Loops.difference ℓC charts ((z ≡ z) , w) connected loops k)
    Marks.charts-exist
    where
    one : isConnected 5 (z ≡ z)
    one = isConnectedPath 5 (isConnectedEM {G' = A} 5) z z
    connected : isConnected 4 (w ≡ w)
    connected = isConnectedPath 4 one w w
    loops : isConnected 3 (Path (w ≡ w) refl refl)
    loops = isConnectedPath 3 connected refl refl

  fifth : CC.PushoutTests.Test l F.Marks.forget-marks base ℓC 5
  fifth = Outer.fifth-from-third-difference difference

  module Fourth (lower : Square.DiagonalSecond F.Marks.flag-diagonal ℓC) where
    module Extend = Square.Fourth F.Marks.flag-diagonal F.Marks.forget-marks
      (λ charts Z cx cl → Marks.WithCharts.Loops.extend ℓC charts Z cx cl)
      Marks.charts-exist lower using (fourth)
    fourth : CC.PushoutTests.Test l F.Marks.forget-marks base ℓC 4
    fourth = Outer.fourth-from-third-extension (Extend.fourth l base)
