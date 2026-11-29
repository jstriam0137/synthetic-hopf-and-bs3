{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.Spheres.Real.ChartEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.List using ([])
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt*)
open import Hopf.Spheres.Index using (real)
open import Hopf.Geometry.GridCells using (head)
open import Hopf.Geometry.GridUnitPrincipalCarriers using (left)
open import Hopf.Geometry.WallSuspensionModel using (WallSphere; chart)
import Hopf.Geometry.ProductSphereChart15 as Product
import Hopf.Geometry.GridUnitAxisChart17 as Axis
import Hopf.Geometry.GridUnitAxisIdentitySection9 as Identity
import Hopf.Spheres.Real.SignCells as F
import Hopf.Spheres.Real.WallVertex as Walls
open F using (module D; corner)
open Walls using (pole)

module P = Product.Construction 128 0 0 (127 , refl) (14 , refl) (14 , refl)
module A = Axis.Construction real left
module V = Walls.Construction D.AmbientInput D.AmbientProper D.AmbientFace
  D.ambient-weaken D.ambient-face-refl D.ambient-rank
module W = V.W

leftWall rightWall : W.FacetPair
leftWall = P.A.coordinate-wall (λ p → head (fst p)) (λ h → fst (fst h))
rightWall = P.A.coordinate-wall (λ p → head (snd p)) (λ h → fst (snd h))

module Pair (X : Type₀) (x y : Bool) where
  p = corner x y
  module T = P.Target X
  module B = T.D
  module At = V.At p refl X
  module Outer = At.Chart B.rightRoom B.P B.rho
  module Inner = At.Chart W.full X (P.C.const17 (W.holds W.full))

  rightMem : W.holds B.rightRoom p
  rightMem = tt* , P.A.boundary-to-support 1 snd (λ h → snd h) p (F.poleBoundary y)
  wallMem : W.holds B.finalRoom p
  wallMem = P.G.boundary-to-product-walls p (F.valid x y)

  outerSide : (s : Bool) → W.holds (Outer.signed leftWall s) (corner s y)
  outerSide true = refl
  outerSide false = refl
  innerSide : (s : Bool) → W.holds (Inner.signed rightWall s) (corner x s)
  innerSide true = refl
  innerSide false = refl

  leftPole : (s : Bool) → Iso.fun P.leftDomain (pole s) ≡ s
  leftPole true = refl
  leftPole false = refl
  rightPole : (s : Bool) → Iso.fun P.rightDomain (pole s) ≡ s
  rightPole true = refl
  rightPole false = refl

  sourceValue : P.C.Certificate P.ValidInput p → P.C.Cochain15 P.ValidInput X → X
  sourceValue w = V.V.At.evaluate15 P.ValidInput p refl w X

  abstract
    beta : (w : P.C.Certificate P.ValidInput p) (g : Bool × Bool → X) →
      sourceValue w (equivFun T.productChart15 g) ≡ g (x , y)
    beta w g =
      At.useMembership B.finalRoom (P.C.mapCertificate P.G.boundary-to-product-walls w) wallMem _
      ∙ cong (At.sample B.finalRoom wallMem)
          (cong (λ m → equivFun (chart m) raw) B.outerModelReadback)
      ∙ Outer.atCap leftWall [] B.rightRoom (λ q v → v)
          (B.liftClips P.G.left-walls W.full B.rightRoom (λ q v → v) (λ q v → v)
            (P.B.Target.iteratedProductSolid X (14 , refl)))
          x wallMem (rightMem , outerSide x) rightMem raw
      ∙ cong (At.sample B.rightRoom rightMem)
          (cong (λ m → equivFun (chart m) (raw (pole x))) B.rightModelReadback)
      ∙ Inner.atCap rightWall [] W.full (λ q v → v) B.rightReady
          y rightMem (tt* , innerSide y) tt* (raw (pole x))
      ∙ cong₂ (λ u v → g (u , v)) (leftPole x) (rightPole y)
      where
      raw : WallSphere 1 → B.P
      raw u v = g (Iso.fun P.leftDomain u , Iso.fun P.rightDomain v)

module Target (s : Bool) where
  p = corner true s
  module T = A.Target Bool
  module At = V.At p refl Bool
  module Chart = At.Chart (A.A.axisRoom left) Bool (P.C.const17 (W.holds (A.A.axisRoom left)))

  axisMem : W.holds (A.A.axisRoom left) p
  axisMem = refl
  wallMem : W.holds (A.A.axisWalls left) p
  wallMem = A.A.axis-boundary-in-walls left p (refl , F.poleBoundary s)
  signedMem : (t : Bool) → W.holds (Chart.signed rightWall t) (corner true t)
  signedMem true = refl
  signedMem false = refl

  axisPole : (t : Bool) → Iso.fun A.sphereDomain (pole t) ≡ t
  axisPole true = refl
  axisPole false = refl

  targetValue : P.C.Certificate (A.G.AxisBoundary left) p →
    P.C.Cochain9 (A.G.AxisBoundary left) Bool → Bool
  targetValue w = V.V.At.evaluate9 (A.G.AxisBoundary left) p refl w Bool

  abstract
    identityBeta : (w : P.C.Certificate (A.G.AxisBoundary left) p) →
      targetValue w (Identity.Construction.identitySection real left) ≡ s
    identityBeta w =
      At.useMembership (A.A.axisWalls left)
        (P.C.mapCertificate (A.A.axis-boundary-in-walls left) w) wallMem _
      ∙ Chart.atCap rightWall [] (A.A.axisRoom left) (λ q v → v) T.clippedCoefficients
          s wallMem (axisMem , signedMem s) axisMem (Iso.fun A.sphereDomain)
      ∙ axisPole s
