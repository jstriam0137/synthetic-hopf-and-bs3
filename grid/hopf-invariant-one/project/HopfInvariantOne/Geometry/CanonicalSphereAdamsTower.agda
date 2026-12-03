{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalSphereAdamsTower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteEMConnectivity as EM
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsStageSplitting as Fin
import HopfInvariantOne.Geometry.AdamsStageFiniteKernel as Kernel

module Window (base w : ℕ) (room : w ≤ base) where
  module T = Stages.Window base w room using (Layer; Tower; forget)
  module B = Build.Window base w room using (Connected; Finite; sphere-finite; construct; a)
  module At (h : ℕ) where
    k = h + base
    N = 2 + k
    module I = Sphere.Initial (suc k) using (coordinates; observations; module S; restriction-zero)
    X = S₊∙ N
    first : T.Layer h X
    T.Layer.L first = I.coordinates
    T.Layer.obs first = I.observations
    T.Layer.offset first _ = 0
    T.Layer.within first _ = zero-≤
    T.Layer.degree first _ = +-zero N
    T.Layer.connected first = sphereConnected N
    T.Layer.kills first r _ = I.restriction-zero (N + r)
    T.Layer.kills-preceding first r _ = I.restriction-zero (suc k + r)
    module F = T.Layer first using (weak; minimum)
    private
      next-connected : B.Connected h I.S.next
      next-connected = EM.StageConnectivity.next-connected I.observations N F.weak F.minimum
      next-finite : B.Finite h I.S.next
      next-finite r ok = Kernel.At.Zero.finite I.S.projection (suc k + r) (I.restriction-zero (suc k + r))
        (Fin.Window.At.finite base w room first r ok) (B.sphere-finite (suc h) r ok)
    abstract
      continuation : PT.∥ T.Tower h I.S.next ∥₁
      continuation = PT.map (T.forget h I.S.next next-connected next-finite) (B.construct h I.S.next next-connected next-finite)
