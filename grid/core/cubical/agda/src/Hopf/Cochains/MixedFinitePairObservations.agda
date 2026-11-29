{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Cochains.MixedFinitePairObservations where

-- Concrete dimensions supply only their finite wall lists and bounds.
-- The complete mixed unit equations use the same wall proof and the
-- literal, independently assembled PairGrid axis chart9 on both sides.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma using (_×_)
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide; left; right)
open import Hopf.Homotopy.RetractHomotopyNormalization using (UniformLoops)
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Geometry.GridUnitPrincipalCarriers as Principal
import Hopf.Geometry.GridUnitAxisClips as Clips
import Hopf.Geometry.GridUnitAxisRegions as Regions
import Hopf.Cochains.BoundedCochains as Cochains
import Hopf.Cochains.BoundedPost10 as Post
import Hopf.Geometry.ProductSphereChart15 as Products
import Hopf.Cochains.UniformProductChart15 as UniformProducts
import Hopf.Cochains.MixedProductSphereObservations15 as Mixed
import Hopf.Geometry.GridUnitAxisChart9 as AxisCharts

module Geometry (a : AlgebraCase) where
  module D = Data.Construction a
    using (AmbientInput; AmbientProper; AmbientFace; ambient-weaken;
      ambient-rank; ValidInput)
  module G = Principal.Construction a
    using (AxisBoundary; axis-in-product-boundary; axis-in-positive-cap)
  module A = Clips.Construction a
    using (axisRoom; axis-boundary-in-walls; walls-in-axis-boundary)
  module R = Regions.Construction a using (axisRegion)
  module C = Cochains.Construction D.AmbientInput D.AmbientProper
    D.AmbientFace D.ambient-weaken D.ambient-rank
    using (Cochain15; Cochain9; res15; lower10; lower11; lower12;
      lower13; lower14; lower15)
  module P = Post.Construction D.AmbientInput D.AmbientProper
    D.AmbientFace D.ambient-weaken D.ambient-rank using (post9)

  SourceSection : Type₀ → Type₀
  SourceSection X = C.Cochain15 D.ValidInput X
  AxisSection : UnitSide → Type₀ → Type₀
  AxisSection side Y = C.Cochain9 (G.AxisBoundary side) Y

  observe15 : (side : UnitSide) {X Y : Type₀} → (X → Y) →
    SourceSection X → AxisSection side Y
  observe15 side h s = P.post9 (G.AxisBoundary side) h
    (C.lower10 (C.lower11 (C.lower12 (C.lower13
      (C.lower14 (C.lower15 (C.res15 (G.axis-in-product-boundary side) s)))))))

sourceChart : (a : AlgebraCase) (X : Type₀) →
  (Sphere a × Sphere a → X) ≃ Geometry.SourceSection a X
sourceChart = UniformProducts.pairChart

unitPole : (a : AlgebraCase) → Sphere a
unitPole real = Mixed.Construction.leftPole 128 0 0 (127 , refl)
  (14 , refl) (14 , refl)
unitPole complex = Mixed.Construction.leftPole 128 1 1 (127 , refl)
  (12 , refl) (12 , refl)
unitPole quaternionic = Mixed.Construction.leftPole 128 3 3 (127 , refl)
  (8 , refl) (8 , refl)
unitPole octonionic = Mixed.Construction.leftPole 128 7 7 (127 , refl)
  (0 , refl) (0 , refl)

module Real (X Y L : Type₀) (loops : UniformLoops Y L) (h : X → Y) where
  module F = Geometry real
  module M = Mixed.Construction 128 0 0 (127 , refl) (14 , refl) (14 , refl)
    using (leftPole; rightPole; module Coefficients)
  module C = M.Coefficients X Y L loops h using (module Left; module Right)
  module LeftTarget = AxisCharts.Construction.Target real left Y
    using (clippedCoefficients; sphereChart)
  module RightTarget = AxisCharts.Construction.Target real right Y
    using (clippedCoefficients; sphereChart)

  module Left = C.Left (F.R.axisRegion left) (F.A.axisRoom left)
    (F.G.axis-in-product-boundary left) (F.G.axis-in-positive-cap left)
    (F.A.axis-boundary-in-walls left) (F.A.walls-in-axis-boundary left)
    LeftTarget.clippedCoefficients using (axisChart9; sliceLaw15)
  module Right = C.Right (F.R.axisRegion right) (F.A.axisRoom right)
    (F.G.axis-in-product-boundary right) (F.G.axis-in-positive-cap right)
    (F.A.axis-boundary-in-walls right) (F.A.walls-in-axis-boundary right)
    RightTarget.clippedCoefficients using (axisChart9; sliceLaw15)

  abstract
    leftChartReadback : equivFun Left.axisChart9 ≡ equivFun LeftTarget.sphereChart
    leftChartReadback = refl
    rightChartReadback : equivFun Right.axisChart9 ≡ equivFun RightTarget.sphereChart
    rightChartReadback = refl
    samePole : M.leftPole ≡ M.rightPole
    samePole = refl

    leftObservation : (g : Sphere real × Sphere real → X) →
      F.observe15 left h (equivFun (sourceChart real X) g) ≡
      equivFun LeftTarget.sphereChart (λ y → h (g (unitPole real , y)))
    leftObservation g = Left.sliceLaw15 g
      ∙ cong (λ k → k (λ y → h (g (unitPole real , y)))) leftChartReadback

    rightObservation : (g : Sphere real × Sphere real → X) →
      F.observe15 right h (equivFun (sourceChart real X) g) ≡
      equivFun RightTarget.sphereChart (λ x → h (g (x , unitPole real)))
    rightObservation g = Right.sliceLaw15 g
      ∙ cong (λ k → k (λ x → h (g (x , M.rightPole)))) rightChartReadback
      ∙ cong (λ e → equivFun RightTarget.sphereChart (λ x → h (g (x , e))))
          (sym samePole)

module Complex (X Y L : Type₀) (loops : UniformLoops Y L) (h : X → Y) where
  module F = Geometry complex
  module M = Mixed.Construction 128 1 1 (127 , refl) (12 , refl) (12 , refl)
    using (leftPole; rightPole; module Coefficients)
  module C = M.Coefficients X Y L loops h using (module Left; module Right)
  module LeftTarget = AxisCharts.Construction.Target complex left Y
    using (clippedCoefficients; sphereChart)
  module RightTarget = AxisCharts.Construction.Target complex right Y
    using (clippedCoefficients; sphereChart)

  module Left = C.Left (F.R.axisRegion left) (F.A.axisRoom left)
    (F.G.axis-in-product-boundary left) (F.G.axis-in-positive-cap left)
    (F.A.axis-boundary-in-walls left) (F.A.walls-in-axis-boundary left)
    LeftTarget.clippedCoefficients using (axisChart9; sliceLaw15)
  module Right = C.Right (F.R.axisRegion right) (F.A.axisRoom right)
    (F.G.axis-in-product-boundary right) (F.G.axis-in-positive-cap right)
    (F.A.axis-boundary-in-walls right) (F.A.walls-in-axis-boundary right)
    RightTarget.clippedCoefficients using (axisChart9; sliceLaw15)

  abstract
    leftChartReadback : equivFun Left.axisChart9 ≡ equivFun LeftTarget.sphereChart
    leftChartReadback = refl
    rightChartReadback : equivFun Right.axisChart9 ≡ equivFun RightTarget.sphereChart
    rightChartReadback = refl
    samePole : M.leftPole ≡ M.rightPole
    samePole = refl

    leftObservation : (g : Sphere complex × Sphere complex → X) →
      F.observe15 left h (equivFun (sourceChart complex X) g) ≡
      equivFun LeftTarget.sphereChart (λ y → h (g (unitPole complex , y)))
    leftObservation g = Left.sliceLaw15 g
      ∙ cong (λ k → k (λ y → h (g (unitPole complex , y)))) leftChartReadback

    rightObservation : (g : Sphere complex × Sphere complex → X) →
      F.observe15 right h (equivFun (sourceChart complex X) g) ≡
      equivFun RightTarget.sphereChart (λ x → h (g (x , unitPole complex)))
    rightObservation g = Right.sliceLaw15 g
      ∙ cong (λ k → k (λ x → h (g (x , M.rightPole)))) rightChartReadback
      ∙ cong (λ e → equivFun RightTarget.sphereChart (λ x → h (g (x , e))))
          (sym samePole)

module Quaternion (X Y L : Type₀) (loops : UniformLoops Y L) (h : X → Y) where
  module F = Geometry quaternionic
  module M = Mixed.Construction 128 3 3 (127 , refl) (8 , refl) (8 , refl)
    using (leftPole; rightPole; module Coefficients)
  module C = M.Coefficients X Y L loops h using (module Left; module Right)
  module LeftTarget = AxisCharts.Construction.Target quaternionic left Y
    using (clippedCoefficients; sphereChart)
  module RightTarget = AxisCharts.Construction.Target quaternionic right Y
    using (clippedCoefficients; sphereChart)

  module Left = C.Left (F.R.axisRegion left) (F.A.axisRoom left)
    (F.G.axis-in-product-boundary left) (F.G.axis-in-positive-cap left)
    (F.A.axis-boundary-in-walls left) (F.A.walls-in-axis-boundary left)
    LeftTarget.clippedCoefficients using (axisChart9; sliceLaw15)
  module Right = C.Right (F.R.axisRegion right) (F.A.axisRoom right)
    (F.G.axis-in-product-boundary right) (F.G.axis-in-positive-cap right)
    (F.A.axis-boundary-in-walls right) (F.A.walls-in-axis-boundary right)
    RightTarget.clippedCoefficients using (axisChart9; sliceLaw15)

  abstract
    leftChartReadback : equivFun Left.axisChart9 ≡ equivFun LeftTarget.sphereChart
    leftChartReadback = refl
    rightChartReadback : equivFun Right.axisChart9 ≡ equivFun RightTarget.sphereChart
    rightChartReadback = refl
    samePole : M.leftPole ≡ M.rightPole
    samePole = refl

    leftObservation : (g : Sphere quaternionic × Sphere quaternionic → X) →
      F.observe15 left h (equivFun (sourceChart quaternionic X) g) ≡
      equivFun LeftTarget.sphereChart (λ y → h (g (unitPole quaternionic , y)))
    leftObservation g = Left.sliceLaw15 g
      ∙ cong (λ k → k (λ y → h (g (unitPole quaternionic , y)))) leftChartReadback

    rightObservation : (g : Sphere quaternionic × Sphere quaternionic → X) →
      F.observe15 right h (equivFun (sourceChart quaternionic X) g) ≡
      equivFun RightTarget.sphereChart (λ x → h (g (x , unitPole quaternionic)))
    rightObservation g = Right.sliceLaw15 g
      ∙ cong (λ k → k (λ x → h (g (x , M.rightPole)))) rightChartReadback
      ∙ cong (λ e → equivFun RightTarget.sphereChart (λ x → h (g (x , e))))
          (sym samePole)

module Octonion (X Y L : Type₀) (loops : UniformLoops Y L) (h : X → Y) where
  module F = Geometry octonionic
  module M = Mixed.Construction 128 7 7 (127 , refl) (0 , refl) (0 , refl)
    using (leftPole; rightPole; module Coefficients)
  module C = M.Coefficients X Y L loops h using (module Left; module Right)
  module LeftTarget = AxisCharts.Construction.Target octonionic left Y
    using (clippedCoefficients; sphereChart)
  module RightTarget = AxisCharts.Construction.Target octonionic right Y
    using (clippedCoefficients; sphereChart)

  module Left = C.Left (F.R.axisRegion left) (F.A.axisRoom left)
    (F.G.axis-in-product-boundary left) (F.G.axis-in-positive-cap left)
    (F.A.axis-boundary-in-walls left) (F.A.walls-in-axis-boundary left)
    LeftTarget.clippedCoefficients using (axisChart9; sliceLaw15)
  module Right = C.Right (F.R.axisRegion right) (F.A.axisRoom right)
    (F.G.axis-in-product-boundary right) (F.G.axis-in-positive-cap right)
    (F.A.axis-boundary-in-walls right) (F.A.walls-in-axis-boundary right)
    RightTarget.clippedCoefficients using (axisChart9; sliceLaw15)

  abstract
    leftChartReadback : equivFun Left.axisChart9 ≡ equivFun LeftTarget.sphereChart
    leftChartReadback = refl
    rightChartReadback : equivFun Right.axisChart9 ≡ equivFun RightTarget.sphereChart
    rightChartReadback = refl
    samePole : M.leftPole ≡ M.rightPole
    samePole = refl

    leftObservation : (g : Sphere octonionic × Sphere octonionic → X) →
      F.observe15 left h (equivFun (sourceChart octonionic X) g) ≡
      equivFun LeftTarget.sphereChart (λ y → h (g (unitPole octonionic , y)))
    leftObservation g = Left.sliceLaw15 g
      ∙ cong (λ k → k (λ y → h (g (unitPole octonionic , y)))) leftChartReadback

    rightObservation : (g : Sphere octonionic × Sphere octonionic → X) →
      F.observe15 right h (equivFun (sourceChart octonionic X) g) ≡
      equivFun RightTarget.sphereChart (λ x → h (g (x , unitPole octonionic)))
    rightObservation g = Right.sliceLaw15 g
      ∙ cong (λ k → k (λ x → h (g (x , M.rightPole)))) rightChartReadback
      ∙ cong (λ e → equivFun RightTarget.sphereChart (λ x → h (g (x , e))))
          (sym samePole)

leftObservation : (a : AlgebraCase) (X Y L : Type₀) → UniformLoops Y L →
  (h : X → Y) (g : Sphere a × Sphere a → X) →
  Geometry.observe15 a left h (equivFun (sourceChart a X) g) ≡
  equivFun (AxisCharts.Construction.Target.sphereChart a left Y)
    (λ y → h (g (unitPole a , y)))
leftObservation real X Y L loops h = Real.leftObservation X Y L loops h
leftObservation complex X Y L loops h = Complex.leftObservation X Y L loops h
leftObservation quaternionic X Y L loops h = Quaternion.leftObservation X Y L loops h
leftObservation octonionic X Y L loops h = Octonion.leftObservation X Y L loops h

rightObservation : (a : AlgebraCase) (X Y L : Type₀) → UniformLoops Y L →
  (h : X → Y) (g : Sphere a × Sphere a → X) →
  Geometry.observe15 a right h (equivFun (sourceChart a X) g) ≡
  equivFun (AxisCharts.Construction.Target.sphereChart a right Y)
    (λ x → h (g (x , unitPole a)))
rightObservation real X Y L loops h = Real.rightObservation X Y L loops h
rightObservation complex X Y L loops h = Complex.rightObservation X Y L loops h
rightObservation quaternionic X Y L loops h = Quaternion.rightObservation X Y L loops h
rightObservation octonionic X Y L loops h = Octonion.rightObservation X Y L loops h
