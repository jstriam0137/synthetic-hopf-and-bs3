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

-- Sampling at a signed cap, followed by its use on pairs of poles.
private
  module Walls where
    open import Cubical.Data.List using (List; _∷_; length)
    open import Cubical.Data.Nat using (ℕ)
    open import Cubical.HITs.Susp.Base using (Susp; north; south)
    import Hopf.Geometry.WallSectionPoles17 as Poles
    import Hopf.Cochains.BoundedVertex as Vertex

    pole : ∀ {ℓ} {A : Type ℓ} → Bool → Susp A
    pole true = north
    pole false = south

    module Construction {ℓ : Level} (Cell : Type ℓ) (pr le : Cell → Cell → Type ℓ)
      (weak : {p q : Cell} → pr p q → le p q) (ident : (p : Cell) → le p p)
      (rank : Cell → ℕ) where
      module Q = Poles.Construction Cell pr le weak ident rank
      module W = Q.W
      module C = Q.C
      module V = Vertex.Construction Cell pr le weak rank

      module At (p : Cell) (rank0 : rank p ≡ 0) (X : Type ℓ) where
        cert : (U : W.Region) → W.holds U p → C.Certificate (W.holds U) p
        cert U mem q h = W.down U h mem

        module E (U : W.Region) (mem : W.holds U p) =
          V.At (W.holds U) p rank0 (cert U mem) X

        sample : (U : W.Region) → W.holds U p → C.Cochain17 (W.holds U) X → X
        sample U mem = E.evaluate17 U mem

        abstract
          useMembership : (U : W.Region) (w : C.Certificate (W.holds U) p)
            (v : W.holds U p) (s : C.Cochain17 (W.holds U) X) →
            V.At.evaluate17 (W.holds U) p rank0 w X s ≡ sample U v s
          useMembership U w v s = cong
            (λ t → V.At.evaluate17 (W.holds U) p rank0 t X s)
            (funExt λ q → funExt λ h → W.prop U q (w q h) (cert U v q h))

        abstract
          restriction : (U V : W.Region) (j : W.Inclusion U V)
            (u : W.holds U p) (v : W.holds V p) (s : C.Cochain17 (W.holds V) X) →
            sample U u (C.res17 j s) ≡ sample V v s
          restriction U V j u v s = cong
            (λ w → Vertex.Construction.At.evaluate17 Cell pr le weak rank (W.holds V) p rank0 w X s)
            (funExt λ q → funExt λ h → W.prop V q (j q (cert U u q h)) (cert V v q h))

        module Chart (ambient : W.Region) (P : Type ℓ) (rho : P → C.Cochain17 (W.holds ambient) X) where
          module S = Q.Target X ambient P rho
          module Co = S.Coeff

          signed : W.FacetPair → Bool → W.Region
          signed f true = W.positive f
          signed f false = W.negative f

          capInto : (f : W.FacetPair) (fs : List W.FacetPair) (b : W.Region) (s : Bool) →
            W.Inclusion (W.clip b (signed f s)) (W.walls (f ∷ fs) b)
          capInto f fs b true = S.positiveCapInto f fs b
          capInto f fs b false = W.rightIn (W.negative-cover fs b f)

          abstract
            signedCap : (f : W.FacetPair) (fs : List W.FacetPair) (b : W.Region) (j : W.Inclusion b ambient)
              (ready : W.AllClips Co.CoefficientRoom (f ∷ fs) b) (s : Bool)
              (g : Susp (WallSphere (length fs)) → P) →
              C.res17 (capInto f fs b s) (equivFun (chart (Co.wallModel (f ∷ fs) b j ready)) g)
                ≡ C.res17 (λ q h → j q (fst h)) (rho (g (pole s)))
            signedCap f fs b j ready true g = S.capObservation f fs b j ready g
            signedCap f fs b j (W.clips-step hb hp hn) false g =
              cong (C.res17 (W.rightIn (W.negative-cover fs b f)))
                (cong (λ e → equivFun e g) Step.modelStep) ∙ Step.Pole.rightObservation g
              where module Step = S.Step f fs b j hb hp hn

            atCap : (f : W.FacetPair) (fs : List W.FacetPair) (b : W.Region) (j : W.Inclusion b ambient)
              (ready : W.AllClips Co.CoefficientRoom (f ∷ fs) b) (s : Bool)
              (w : W.holds (W.walls (f ∷ fs) b) p) (c : W.holds (W.clip b (signed f s)) p)
              (v : W.holds ambient p) (g : Susp (WallSphere (length fs)) → P) →
              sample (W.walls (f ∷ fs) b) w (equivFun (chart (Co.wallModel (f ∷ fs) b j ready)) g)
              ≡ sample ambient v (rho (g (pole s)))
            atCap f fs b j ready s w c v g =
              sym (restriction cap (W.walls (f ∷ fs) b) (capInto f fs b s) c w _)
              ∙ cong (sample cap c) (signedCap f fs b j ready s g)
              ∙ restriction cap ambient (λ q h → j q (fst h)) c v _
              where
              cap : W.Region
              cap = W.clip b (signed f s)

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
