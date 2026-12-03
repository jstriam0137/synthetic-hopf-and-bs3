{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeCornerReadout where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.HITs.SmashProduct.Base using (_⋀_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedComp)
open import Cubical.Algebra.AbGroup.Base using (AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Realization)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (module StageConnectivity)
open import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality using (stage-homogeneous)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Join
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.LoopMappingPairing as Pair
import HopfInvariantOne.Geometry.SphericalSuspendedPairingPost as Post
import HopfInvariantOne.Geometry.SphericalStaircaseSecondaryLift as Lift
import HopfInvariantOne.Geometry.FinitePageCharacteristicTwo as Two
import HopfInvariantOne.Geometry.LongIntervalSecondary as Long
import HopfInvariantOne.Geometry.LongRelativeCycleHom as Class

-- A source element in the actual target relative fiber with a specified
-- projection. The native three-map theorem constructs this lower lift.
module At (X Y : Pointed₀) {A B : Type₀} (f : typ X → A) (g : typ Y → B) where
  private module J = Join.Construction X Y f g using (actual; module N)
  module To {Z : Pointed₀} {L₀ L₁ L₂ L₃ L₄ : EMCoordinates} (target : Realization Z L₀ L₁ L₂ L₃ L₄)
    (b₃ : (k : Fin (EMCoordinates.count L₃)) → 3 ≤ EMCoordinates.degree L₃ k)
    (b₄ : (k : Fin (EMCoordinates.count L₄)) → 3 ≤ EMCoordinates.degree L₄ k) where
    private
      module T = Realization target using (tower; observations₃; observations₄; module S₃)
      module U = TowerSix T.tower using (X₁; X₃; X₅; i₁; i₂; i₃; i₄)
      low = U.i₁ ∘∙ U.i₂
      high = U.i₃ ∘∙ U.i₄
      connected : isConnected 3 (typ (fiber∙ high))
      connected = isConnectedComp (U.i₃ .fst) (U.i₄ .fst) 3
        (StageConnectivity.projection-connected {X = U.X₃} {L = L₃} T.observations₃ 3 b₃)
        (StageConnectivity.projection-connected {X = T.S₃.next} {L = L₄} T.observations₄ 3 b₄) (pt U.X₃)
    module Along (middle : J.N.P →∙ U.X₃) (top : J.N.Kar →∙ U.X₅)
      (corner : middle ∘∙ J.N.k ≡ high ∘∙ top)
      (relative-product : Susp∙ (J.N.F ⋀ J.N.G) →∙ fiber∙ low)
      (projects : Fiber.projection low ∘∙ relative-product ≡ middle ∘∙ J.actual) where
      private
        module Result = Lift.At.Corner X Y f g T.tower middle top corner connected
          (stage-homogeneous {X = U.X₃} {L = L₃} T.observations₃) using (module On)
      module On (p q : ℕ) (x : πAb p J.N.F .fst) (y : πAb q J.N.G .fst) where
        private
          module A = Result.On p q x y using (n; a; representative; left; right; Readout; computes; left-mixed; right-mixed)
          module W = Long.At T.tower A.n using (module W; module P; module Source)
        open A public using (left; right; left-mixed; right-mixed)
        relative : πAb ((3 + p) + q) (fiber∙ low) .fst
        relative = Pair.Suspended.pairing p q relative-product x y
        cycle : W.P.SH.Cycles .fst
        cycle = W.Source.cycle relative
        product : W.P.SH.Homology .fst
        product = W.Source.class relative
        private
          projects-on-class : W.Source.representative relative ≡ A.representative
          projects-on-class = Post.At.post relative-product (Fiber.projection low) p q x y
            ∙ cong (λ h → Pair.Suspended.pairing p q h x y) projects
        abstract
          differential : W.W.geometric-d₂ .fst product ≡ W.P.TH.class left W.P.TH.Hg.+ W.P.TH.class right
          differential = A.computes cycle
            (cong (πAbMap A.a U.i₂ .fst) (sym projects-on-class) ∙ W.Source.lift-square relative)
            ∙ cong (λ h → h W.P.TH.Hg.+ W.P.TH.class right) (Two.Target.inverse target A.n left)
      module Tensor (p q : ℕ) where
        private
          n = suc (p + q)
          module W = Long.At T.tower n using (module W; module P)
        product-hom : AbGroupHom (πAb p J.N.F ⨂ πAb q J.N.G) W.P.SH.Homology
        product-hom = compGroupHom (Pair.Suspended.tensor-hom p q relative-product) (Class.At.class T.tower n)
        differential-on-generator : (x : πAb p J.N.F .fst) (y : πAb q J.N.G .fst) →
          W.W.geometric-d₂ .fst (product-hom .fst (x ⊗ y)) ≡
          W.P.TH.class (On.left p q x y) W.P.TH.Hg.+ W.P.TH.class (On.right p q x y)
        differential-on-generator = On.differential p q
