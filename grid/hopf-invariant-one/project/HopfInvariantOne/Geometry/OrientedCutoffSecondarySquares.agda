{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OrientedCutoffSecondarySquares where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-refl)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
import HopfInvariantOne.Geometry.OrientedCanonicalCutoffZigzag as Orient
import HopfInvariantOne.Geometry.CanonicalCutoffOverFirst as Restrict
import HopfInvariantOne.Geometry.CanonicalLoopedCutoffNaturality as Looped
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Window
import HopfInvariantOne.Geometry.FiniteEMIteratedSecondaryShift as Up

module At (r w : ℕ) (room : w ≤ 53 + r) (within : 17 ≤ w) where
  private
    small = ≤-trans within room
    module Old = Sphere.Window.At 53 17 (36 , refl) 5 using (first)
    module Mid = Sphere.Window.At (53 + r) 17 small 5 using (first)
    module Wide = Sphere.Window.At (53 + r) w room 5 using (first)
    module Z = Orient.At r w room within using (Base; High; module O; module Given)
  module On (source : Z.Base) (high : Z.High) (joint : Z.Given.Joint source high) (n : ℕ) where
    private
      mid = joint .fst
      module A = Real.SixLayerRealization (Six.Window.Selected.actual 53 17 (36 , refl) (Old.first , source)) using (earlyTower)
      module B = Real.SixLayerRealization (Six.Window.Selected.actual (53 + r) 17 small (Mid.first , mid)) using (earlyTower; firstFive)
      module C = Real.SixLayerRealization (Six.Window.Selected.actual (53 + r) w room (Wide.first , high)) using (earlyTower)
      module Lower = Looped.Window.Towers.On.Early 53 r 17 17 (36 , refl) small ≤-refl
        (Old.first , source) (Mid.first , mid) Z.O.sphere-map (Z.Given.looped-arm source high joint) n
        using (sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)
      module Raise = Up.At.AtDegree B.firstFive r n using (sourceHomologyMap; targetHomologyMap; d2-naturality-hom)
      module Upper = Restrict.At.Given.R.On.Early (53 + r) w 17 room within high mid (joint .snd .fst .fst) (r + n)
        using (sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)
    module Original = Window.Window A.earlyTower n using (source; target; geometric-d₂)
    module Auxiliary = Window.Window B.earlyTower (r + n) using (source; target; geometric-d₂)
    module Higher = Window.Window C.earlyTower (r + n) using (source; target; geometric-d₂)
    old-source = compGroupHom Lower.sourceHomologyMap Raise.sourceHomologyMap
    old-target = compGroupHom Lower.targetHomologyMap Raise.targetHomologyMap
    open Upper public using () renaming (sourceHomologyMap to high-source; targetHomologyMap to high-target)
    abstract
      old-naturality : ∀ x → old-target .fst (Original.geometric-d₂ .fst x) ≡ Auxiliary.geometric-d₂ .fst (old-source .fst x)
      old-naturality x = cong (Raise.targetHomologyMap .fst) (cong (λ h → h .fst x) Lower.d₂-naturality-hom)
        ∙ cong (λ h → h .fst (Lower.sourceHomologyMap .fst x)) Raise.d2-naturality-hom
      high-naturality : ∀ x → high-target .fst (Higher.geometric-d₂ .fst x) ≡ Auxiliary.geometric-d₂ .fst (high-source .fst x)
      high-naturality x = cong (λ h → h .fst x) Upper.d₂-naturality-hom
