{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.WangNativeProductZero where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Selected
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Bar
import HopfInvariantOne.Continuation.AdjacentGeometricVanishing as Adjacent
import HopfInvariantOne.Continuation.WangNativeProductDegrees as Degrees

module At (b c r J : ℕ) (fits : 4 + r ≤ J) where
  private module D = Degrees.At b c r J fits
  module On (room : D.w ≤ suc D.base) (target : Selected.Window.SphereTower (suc D.base) D.w room) where
    private module A = Adjacent.At.On.Differential D.base D.w room Bar.canonical target (3 + r) D.total D.shift D.pair-fits
    open A public using (zero)
