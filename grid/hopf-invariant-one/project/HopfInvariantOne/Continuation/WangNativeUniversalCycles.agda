{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangNativeUniversalCycles where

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
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Product
import HopfInvariantOne.Continuation.CanonicalNativeTwoCycles as Native
import HopfInvariantOne.Continuation.SphereThirdStageGhost as Ghost
import HopfInvariantOne.Continuation.WangNativeProductDegrees as Degrees
import HopfInvariantOne.Continuation.WangNativeProductZero as Adjacent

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
      kill = Ghost.At.kills c w roomR right-tower (CF.twoPower (suc j)) D.right-fits
    module Target (v : Selected.Window.SphereTower P.u w P.room) where
      private
        module N = Native.At.Target (suc b) (suc c) w roomL roomR s t v using (OrientedExtension; extension; module Along)
        module Z = Adjacent.At.On b c r J fits P.room v using (zero)
        module V (e : N.OrientedExtension) = N.Along.Degrees.Result e D.left D.right using (module Cycles)

      open N public using (OrientedExtension; extension)

      module ForCycles (e : N.OrientedExtension) (l : LC.SH.Cycles .fst) (z : RC.SH.Cycles .fst) where
        open V.Cycles e l z kill public using (Representatives; WithLift)
        abstract
          choose : RC.d2 (RC.SH.class z) ≡ RC.TH.Hg.0g → Representatives
          choose = V.Cycles.choose e l z kill Z.zero


          with-lift : RC.d2 (RC.SH.class z) ≡ RC.TH.Hg.0g → WithLift
          with-lift = V.Cycles.with-lift e l z kill Z.zero
