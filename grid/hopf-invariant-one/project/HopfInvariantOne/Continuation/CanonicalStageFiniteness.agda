{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalStageFiniteness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomRed)
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Bound
import HopfInvariantOne.Continuation.SuppliedStageFiniteness as Finite

module At (b w : ℕ) (fits : w ≤ b) (t : Canonical.Factor.Continuation b w fits) where
  private
    module B = Bound.Window b w fits using (a; sphere-finite)
    module S = Sphere.Window.At b w fits 5 using (X; first)
    module T = Canonical.Factor.On b w fits t using (X)
    module G = Finite.At b w fits using (Data; space; data-at; module Degrees)
    native = G.space 6 S.X (S.first , t)

    -- The public six-stage family is defined by this same sequence
    -- of homotopy fibers, followed by its constant continuation.
    stages : (i : ℕ) → native i ≡ T.X i
    stages 0 = refl
    stages 1 = refl
    stages 2 = refl
    stages 3 = refl
    stages 4 = refl
    stages 5 = refl
    stages (suc (suc (suc (suc (suc (suc i)))))) = refl

    info : (i : ℕ) → G.Data (Finite.remaining 6 i) (T.X i)
    info i = subst (G.Data (Finite.remaining 6 i)) (stages i)
      (G.data-at 6 S.X (S.first , t) (sphereConnected (7 + b) , B.sphere-finite 6) i)

  floor : ℕ → ℕ
  floor i = B.a (Finite.remaining 6 i)

  abstract
    connected : (i : ℕ) → isConnected (suc (floor i)) (typ (T.X i))
    connected i = info i .fst

    reduced : (i d : ℕ) → d ≤ floor i + w → isFinSet (coHomRed d ℤ/2 (T.X i))
    reduced i = G.Degrees.reduced (Finite.remaining 6 i) (T.X i) (info i)

    ordinary : (i d : ℕ) → d ≤ floor i + w → isFinSet (coHom d ℤ/2 (typ (T.X i)))
    ordinary i = G.Degrees.ordinary (Finite.remaining 6 i) (T.X i) (info i)
