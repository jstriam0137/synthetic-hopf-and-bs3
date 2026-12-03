{-# OPTIONS --safe --cubical --lossy-unification --syntactic-equality=1 #-}
module Hopf.Geometry.GridUnitAxisIdentity9 where

-- The identity section is constructed by the actual stage17 unit-axis
-- sphere chart and then truncated to nine layers. Its universality is
-- observed through the same mixed chart theorem used for product units.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Hopf.Spheres.Index
open import Hopf.Geometry.GridUnitPrincipalCarriers using (UnitSide)
open import Hopf.Geometry.WallSuspensionModel using (chart)
open import Hopf.Homotopy.RetractHomotopyNormalization using (UniformLoops)
open import Hopf.Homotopy.SphereProbes
import Hopf.Geometry.GridUnitAxisChart17 as Charts17
import Hopf.Geometry.GridUnitAxisIdentitySection9 as Identity
import Hopf.Geometry.GridUnitAxisChart9 as Charts9
import Hopf.Cochains.Stage17DropPostLaws9 as Drop
import Hopf.Cochains.MixedWallNaturality17to9 as Naturality
import Hopf.Geometry.GridUnitPrincipalCarriers as Principal
import Hopf.Geometry.GridUnitAxisClips as Clips
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Cochains.BoundedCochains as Core
import Hopf.Cochains.BoundedPost10 as Post

module Construction (a : AlgebraCase) (side : UnitSide) where
  module D = Data.Construction a
    using (AmbientInput; AmbientProper; AmbientFace; ambient-weaken;
      ambient-rank; ambient-face-refl)
  module P = Principal.Construction a using (Axis; AxisBoundary)
  module A = Clips.Construction a using (axisRoom; axisWalls; axis-boundary-in-walls)
  module G17 = Charts17.Construction a side using (facets; sphereDomain; module Target)
  module G9 = Charts9.Construction a side using (facets; sphereDomain; module Target)
  module C = Core.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-rank using (const17; const9; res17; res9; res-constant17; Cochain9)
  module F = Post.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-rank using (post9)
  module L = Drop.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-rank
    using (drop9; after; postDropConstant; postDropRestriction)
  module N = Naturality.Construction D.AmbientInput D.AmbientProper D.AmbientFace
    D.ambient-weaken D.ambient-face-refl D.ambient-rank using (module Coefficients)

  module Coefficients (X Y LoopType : Type₀) (loops : UniformLoops Y LoopType)
    (f : X → Y) where
    module CX = G17.Target X using (sphereChart; wallChart; clippedCoefficients)
    module CY = G9.Target Y using (sphereChart; wallChart; clippedCoefficients)

    abstract
      constantObservation : (x : X) →
        L.after (P.Axis side) f (C.res17 (λ p u → u) (C.const17 (P.Axis side) x))
          ≡ C.const9 (P.Axis side) (f x)
      constantObservation x = cong (L.after (P.Axis side) f)
        (C.res-constant17 (λ p u → u) x) ∙ L.postDropConstant (P.Axis side) f x

    module Law = N.Coefficients X Y f (A.axisRoom side) (A.axisRoom side)
      (λ p u → u) X Y LoopType loops f
      (C.const17 (P.Axis side)) (C.const9 (P.Axis side))
      constantObservation using (wallRestriction)

    abstract
      sphereChartObservation : (g : Sphere a → X) →
        L.after (P.AxisBoundary side) f (equivFun CX.sphereChart g)
          ≡ equivFun CY.sphereChart (f ∘ g)
      sphereChartObservation g =
        sym (L.postDropRestriction (A.axis-boundary-in-walls side) f
          (equivFun (chart CX.wallChart) (g ∘ Iso.fun G17.sphereDomain)))
        ∙ cong (C.res9 (A.axis-boundary-in-walls side))
          (Law.wallRestriction G17.facets (A.axisRoom side) (A.axisRoom side)
            (λ p u → u) (λ p u → u) (λ p u → u)
            CX.clippedCoefficients CY.clippedCoefficients
            (g ∘ Iso.fun G17.sphereDomain))

  module I = Identity.Construction a side using (identitySection)
  open I public using (identitySection)

  Test = Probe (sphere-dimension a)

  abstract
    identityUniversal : isEquiv (λ (f : Sphere a → Test) →
      F.post9 (P.AxisBoundary side) f identitySection)
    identityUniversal = subst isEquiv
      (sym (funExt (λ f → Coefficients.sphereChartObservation (Sphere a) Test
        (ProbeLoops (sphere-dimension a)) (probeUniformLoops (sphere-dimension a))
        f (idfun (Sphere a)))))
      (snd (G9.Target.sphereChart Test))
