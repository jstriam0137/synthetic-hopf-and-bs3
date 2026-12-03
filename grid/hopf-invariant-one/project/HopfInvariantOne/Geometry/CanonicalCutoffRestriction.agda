{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalCutoffRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+ˡ)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteAdamsTowerNaturality as Natural

-- Compare different cutoffs at the same bottom degree.  Every observation
-- of the smaller target lies in the range killed by the larger source.
module At (base w v : ℕ) (room : w ≤ base) (narrow : v ≤ w) where
  private
    target-room : v ≤ base
    target-room = ≤-trans narrow room
    module S = Stages.Window base w room using (Tower)
    module T = Stages.Window base v target-room using (Layer; Tower)
    bound : {h : ℕ} {X : Pointed₀} (l : T.Layer h X) →
      Natural.Below (T.Layer.L l) ((2 + (h + base)) + w)
    bound {h} l j = subst (_≤ ((2 + (h + base)) + w)) (T.Layer.degree l j)
      (≤-+ˡ {k = 2 + (h + base)} (≤-trans (T.Layer.within l j) narrow))

  module Towers {X Y : Pointed₀} (source : S.Tower 6 X) (target : T.Tower 6 Y)
    (bottom : X →∙ Y) where
    private
      module R = Six.Window.Selected base v target-room target using (actual)
      module N = Natural.Window.Into base w room source R.actual bottom using (module C; Bounds; module Bounded; module On)
      bounds : N.Bounds
      N.Bounds.bound₀ bounds = bound (target .fst)
      N.Bounds.bound₁ bounds = bound (target .snd .fst)
      N.Bounds.bound₂ bounds = bound (target .snd .snd .fst)
      N.Bounds.bound₃ bounds = bound (target .snd .snd .snd .fst)
      N.Bounds.bound₄ bounds = bound (target .snd .snd .snd .snd .fst)
      N.Bounds.bound₅ bounds = bound (target .snd .snd .snd .snd .snd .fst)
    open N.C public using (TowerMap)
    compare : PT.∥ TowerMap ∥₁
    compare = N.Bounded.compare bounds
    module On (map : TowerMap) (degree : ℕ) = N.On map degree using (module Early; module Late)
