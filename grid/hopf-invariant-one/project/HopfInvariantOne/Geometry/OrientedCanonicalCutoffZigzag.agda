{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OrientedCanonicalCutoffZigzag where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-refl)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalLoopedCutoffTower as Loop
import HopfInvariantOne.Geometry.CanonicalCutoffOverFirst as Restrict
import HopfInvariantOne.Geometry.LoopedSphereFundamental as Unit
import HopfInvariantOne.Geometry.LoopedSphereObservationSquare as Obs

module At (r D : ℕ) (room : D ≤ 53 + r) (narrow : 17 ≤ D) where
  private
    v-room = ≤-trans narrow room
    module F = Sphere.Window.At 53 17 (36 , refl) 5 using (first)
    module G = Sphere.Window.At (53 + r) 17 v-room 5 using (first)
    module L = Loop.Window 53 r 17 17 (36 , refl) v-room ≤-refl
    module R = Restrict.At (53 + r) D 17 room narrow
  orientation = Unit.oriented r 59
  module O = Obs.At orientation using (sphere-map; square; first-map; first-square; comparison; layer-equivalence; is-equivalence-map)
  Base = L.Source
  High = R.Source
  Mid = R.Target

  module Given (s : Base) (high : High) where
    -- The first maps on both arms are fixed, not chosen afresh from
    -- vanishing alone.  The narrow arm is induced by the augmentation square.
    Joint = Σ[ mid ∈ Mid ] (R.Given.Fixed high mid × L.Map 5 s mid O.first-map)
    abstract
      choose : PT.∥ Joint ∥₁
      choose = PT.rec PT.squash₁ (λ { (mid , fixed) →
        PT.map (λ tail → mid , fixed , tail) (L.compare 5 s mid O.first-map) }) (R.target-over high)

    looped-arm : (a : Joint) → L.Map 6 (F.first , s) (G.first , a .fst) O.sphere-map
    looped-arm a = O.first-map , O.first-square , a .snd .snd
