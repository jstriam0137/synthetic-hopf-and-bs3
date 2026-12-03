{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangNativeLeftVanishing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-sucℕ; ≤-trans)
open import Cubical.Data.Sigma using (Σ-syntax; _×_)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Selected
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.CanonicalDyadicSixStageSource as Named
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Product
import HopfInvariantOne.Continuation.WangNativeUniversalCycles as Native
import HopfInvariantOne.Continuation.WangNativeProductDegrees as Degrees

module At (b c r J : ℕ) (fits : 4 + r ≤ J) where
  private module D = Degrees.At b c r J fits
  open D using (j; w)
  module Factors (roomL : w ≤ suc b) (roomR : w ≤ suc c)
    (s : Canonical.Factor.Continuation (suc b) w roomL) (t : Canonical.Factor.Continuation (suc c) w roomR) where
    private
      module P = Product.At (suc b) (suc c) w roomL roomR using (u; room)
      left-tower : Selected.Window.SphereTower (suc b) w roomL
      left-tower = Sphere.Window.At.first (suc b) w roomL 5 , s
      right-tower : Selected.Window.SphereTower (suc c) w roomR
      right-tower = Sphere.Window.At.first (suc c) w roomR 5 , t
      module SL = Selected.Window.Selected (suc b) w roomL left-tower using (actual)
      module SR = Selected.Window.Selected (suc c) w roomR right-tower using (actual)
      module LC = Shift.Window.Differential (Real.SixLayerRealization.earlyTower SL.actual) D.left using (module SH)
      module RC = Shift.Window.Differential (Real.SixLayerRealization.earlyTower SR.actual) D.right using (module SH; module TH; d2)
      module L = Named.Window.In.Actual b w roomL j D.left-fits s using (generator)
      module R = Named.Window.In.Actual c w roomR (suc j) (≤-trans ≤-sucℕ D.right-fits) t using (generator)
    module Target (v : Selected.Window.SphereTower P.u w P.room) where
      private module N = Native.At.Factors.Target b c r J fits roomL roomR s t v using (OrientedExtension; extension; module ForCycles)
      module ForCycles = N.ForCycles

      -- The absolute representatives may vary with the chosen relative
      -- lift. Both original cycle values are recovered by its strict
      -- fiber read maps before the left arm is passed to homology.
      Representatives = PT.∥ Σ[ e ∈ N.OrientedExtension ] Σ[ l ∈ LC.SH.Cycles .fst ]
        Σ[ z ∈ RC.SH.Cycles .fst ] ((LC.SH.class l ≡ L.generator) × (RC.SH.class z ≡ R.generator) ×
          ForCycles.Representatives e l z) ∥₁

      choose : RC.d2 R.generator ≡ RC.TH.Hg.0g → Representatives
      choose killed = PT.rec PT.squash₁ (λ e → PT.rec PT.squash₁ (λ { (l , left-read) → PT.map
        (λ { (z , right-read) → e , l , z , left-read , right-read ,
           ForCycles.choose e l z (cong RC.d2 right-read ∙ killed) })
        (RC.SH.class-surjective R.generator) }) (LC.SH.class-surjective L.generator)) N.extension

      WithLift = PT.∥ Σ[ e ∈ N.OrientedExtension ] Σ[ l ∈ LC.SH.Cycles .fst ]
        Σ[ z ∈ RC.SH.Cycles .fst ] ((LC.SH.class l ≡ L.generator) × (RC.SH.class z ≡ R.generator) ×
          ForCycles.WithLift e l z) ∥₁

      with-lift : RC.d2 R.generator ≡ RC.TH.Hg.0g → WithLift
      with-lift killed = PT.rec PT.squash₁ (λ e → PT.rec PT.squash₁ (λ { (l , left-read) → PT.map
        (λ { (z , right-read) → e , l , z , left-read , right-read ,
           ForCycles.with-lift e l z (cong RC.d2 right-read ∙ killed) })
        (RC.SH.class-surjective R.generator) }) (LC.SH.class-surjective L.generator)) N.extension
