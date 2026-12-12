{-# OPTIONS --safe --cubical --lossy-unification --syntactic-equality=1 #-}
module Hopf.Cochains.MixedProductSphereObservations15 where

-- The literal stage15 product chart has two complete unit observations
-- in the independently constructed stage9 wall charts.  Only the probe
-- coefficient Y carries uniform loops; the original X is arbitrary.

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.Data.Nat.Order as O
open import Cubical.Data.List using (List; length)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp.Base using (north)
open import Hopf.Geometry.GridCells using (head; tail)
open import Hopf.Geometry.WallSuspensionModel using (WallSphere; chart; precomposeIso)
open import Hopf.Homotopy.RetractHomotopyNormalization using (UniformLoops)
import Hopf.Geometry.ProductSphereChart15 as Product
import Hopf.Geometry.ProductBoxSections17 as ProductBoxes
import Hopf.Cochains.BoundedPost10 as PostBase
import Hopf.Cochains.MixedDoubleWallObservations as Mixed
import Hopf.Cochains.Stage15ObservationTransfer as Transfer

module Construction (N m n : ℕ) (positiveN : 0 O.< N)
  (ambientBound : suc m + suc n O.< 17)
  (boundaryBound : m + n O.< 15) where

  module P = Product.Construction N m n positiveN ambientBound boundaryBound
    using (module G; module W; module C; module A; module P;
      module R; module Target; ValidInput; leftDomain; rightDomain; pairDomain)
  module G = P.G
  module W = P.W
  module C = P.C
  module F = Transfer.Construction G.PairCell P.P.PairProper G.PairFace fst
    P.P.pair-rank using (drop15to9; module Coefficients)
  module Post = PostBase.Construction G.PairCell P.P.PairProper G.PairFace fst
    P.P.pair-rank using (post9)

  leftFirst rightFirst : W.FacetPair
  leftFirst = P.A.coordinate-wall (λ p → head (fst p)) (λ h → fst (fst h))
  rightFirst = P.A.coordinate-wall (λ p → head (snd p)) (λ h → fst (snd h))
  leftRest rightRest : List W.FacetPair
  leftRest = P.A.coordinate-walls m (λ p → tail (fst p)) (λ h → snd (fst h))
  rightRest = P.A.coordinate-walls n (λ p → tail (snd p)) (λ h → snd (snd h))

  leftPole : S₊ m
  leftPole = Iso.fun P.leftDomain north
  rightPole : S₊ n
  rightPole = Iso.fun P.rightDomain north

  module Coefficients (X Y LoopType : Type₀) (loops : UniformLoops Y LoopType) (h : X → Y) where
    module TX = P.Target X using (productChart15)
    AxisReady : W.Region → List W.FacetPair → Type₁
    AxisReady = Mixed.Construction.Coefficients.AxisReady
      G.PairCell P.P.PairProper G.PairFace fst P.P.pair-face-refl P.P.pair-rank
      X Y LoopType loops h
    module T = F.Coefficients X Y h using (transfer)

    observe15 : (U : W.Region) → W.Inclusion U G.product-boundary →
      C.Cochain15 P.ValidInput X → C.Cochain9 (W.holds U) Y
    observe15 U j s = Post.post9 (W.holds U) h (F.drop15to9 (C.res15 j s))

    module Left (U b : W.Region)
      (inProduct : W.Inclusion U G.product-boundary)
      (inCap : W.Inclusion b (W.positive leftFirst))
      (intoWalls : W.Inclusion U (W.walls G.right-walls b))
      (outOfWalls : W.Inclusion (W.walls G.right-walls b) U)
      (ready : AxisReady b G.right-walls) where

      module Axis = Mixed.Construction.Coefficients.Left.Axis
        G.PairCell P.P.PairProper G.PairFace fst P.P.pair-face-refl P.P.pair-rank
        X Y LoopType loops h leftFirst leftRest G.right-walls
        (ProductBoxes.Construction.Target.iteratedProductSolid
          N (suc m) (suc n) positiveN X ambientBound)
        b inCap ready using (axisModel; intoProduct; observation)
      module Raw = Mixed.Construction.Coefficients.Left.Product
        G.PairCell P.P.PairProper G.PairFace fst P.P.pair-face-refl P.P.pair-rank
        X Y LoopType loops h leftFirst leftRest G.right-walls
        (ProductBoxes.Construction.Target.iteratedProductSolid
          N (suc m) (suc n) positiveN X ambientBound) using (doubleChart)
      module E = P.R.Regions (W.holds U) (W.holds (W.walls G.right-walls b))
        (W.prop U) (W.prop (W.walls G.right-walls b)) intoWalls outOfWalls Y
        using (restrictionEquiv9)

      axisChart9 : (S₊ n → Y) ≃ C.Cochain9 (W.holds U) Y
      axisChart9 = compEquiv (isoToEquiv (precomposeIso P.rightDomain))
        (compEquiv (chart Axis.axisModel) E.restrictionEquiv9)

      abstract
        inclusionAgreement : Path (W.Inclusion U G.product-walls)
          (λ p u → G.boundary-to-product-walls p (inProduct p u))
          (λ p u → Axis.intoProduct p (intoWalls p u))
        inclusionAgreement = funExt λ p → funExt λ u → W.prop G.product-walls p _ _

        sliceLaw15 : (g : S₊ m × S₊ n → X) →
          observe15 U inProduct (equivFun TX.productChart15 g) ≡
          equivFun axisChart9 (λ y → h (g (leftPole , y)))
        sliceLaw15 g = T.transfer
          (W.holds U) P.ValidInput (W.holds G.product-walls)
          (W.holds (W.walls G.right-walls b))
          inProduct G.boundary-to-product-walls intoWalls Axis.intoProduct
          inclusionAgreement raw observed (Axis.observation rawFunction)
          where
          rawFunction : WallSphere (length G.left-walls) × WallSphere (length G.right-walls) → X
          rawFunction p = g (Iso.fun P.pairDomain p)
          raw : C.Cochain17 (W.holds G.product-walls) X
          raw = equivFun Raw.doubleChart rawFunction
          observed : C.Cochain9 (W.holds (W.walls G.right-walls b)) Y
          observed = equivFun (chart Axis.axisModel)
            (λ y → h (rawFunction (north , y)))

    module Right (U b : W.Region)
      (inProduct : W.Inclusion U G.product-boundary)
      (inCap : W.Inclusion b (W.positive rightFirst))
      (intoWalls : W.Inclusion U (W.walls G.left-walls b))
      (outOfWalls : W.Inclusion (W.walls G.left-walls b) U)
      (ready : AxisReady b G.left-walls) where

      module Axis = Mixed.Construction.Coefficients.Right.Axis
        G.PairCell P.P.PairProper G.PairFace fst P.P.pair-face-refl P.P.pair-rank
        X Y LoopType loops h G.left-walls rightFirst rightRest
        (ProductBoxes.Construction.Target.iteratedProductSolid
          N (suc m) (suc n) positiveN X ambientBound)
        b inCap ready using (axisModel; intoProduct; observation)
      module Raw = Mixed.Construction.Coefficients.Right.Product
        G.PairCell P.P.PairProper G.PairFace fst P.P.pair-face-refl P.P.pair-rank
        X Y LoopType loops h G.left-walls rightFirst rightRest
        (ProductBoxes.Construction.Target.iteratedProductSolid
          N (suc m) (suc n) positiveN X ambientBound) using (doubleChart)
      module E = P.R.Regions (W.holds U) (W.holds (W.walls G.left-walls b))
        (W.prop U) (W.prop (W.walls G.left-walls b)) intoWalls outOfWalls Y
        using (restrictionEquiv9)

      axisChart9 : (S₊ m → Y) ≃ C.Cochain9 (W.holds U) Y
      axisChart9 = compEquiv (isoToEquiv (precomposeIso P.leftDomain))
        (compEquiv (chart Axis.axisModel) E.restrictionEquiv9)

      abstract
        inclusionAgreement : Path (W.Inclusion U G.product-walls)
          (λ p u → G.boundary-to-product-walls p (inProduct p u))
          (λ p u → Axis.intoProduct p (intoWalls p u))
        inclusionAgreement = funExt λ p → funExt λ u → W.prop G.product-walls p _ _

        sliceLaw15 : (g : S₊ m × S₊ n → X) →
          observe15 U inProduct (equivFun TX.productChart15 g) ≡
          equivFun axisChart9 (λ x → h (g (x , rightPole)))
        sliceLaw15 g = T.transfer
          (W.holds U) P.ValidInput (W.holds G.product-walls)
          (W.holds (W.walls G.left-walls b))
          inProduct G.boundary-to-product-walls intoWalls Axis.intoProduct
          inclusionAgreement raw observed (Axis.observation rawFunction)
          where
          rawFunction : WallSphere (length G.left-walls) × WallSphere (length G.right-walls) → X
          rawFunction p = g (Iso.fun P.pairDomain p)
          raw : C.Cochain17 (W.holds G.product-walls) X
          raw = equivFun Raw.doubleChart rawFunction
          observed : C.Cochain9 (W.holds (W.walls G.left-walls b)) Y
          observed = equivFun (chart Axis.axisModel)
            (λ x → h (rawFunction (x , north)))
