{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalLoopedCutoffNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; isHomogeneousPath)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence)
open import HopfInvariantOne.Geometry.CanonicalTowerLoopShift using (loop-tower)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality as Finite
import HopfInvariantOne.Geometry.ShiftedTowerNaturality as Natural
import HopfInvariantOne.Geometry.CanonicalLoopedCutoffTower as Compare
open Natural.HomogeneousLayers

private
  fiber-homogeneous : {A B : Pointed₀} (f : A →∙ B) (r : ℕ) → isHomogeneous (fiber∙ f)
    → isHomogeneous (fiber∙ (Ω^→ r f))
  fiber-homogeneous f zero homogeneous = homogeneous
  fiber-homogeneous f (suc r) homogeneous = subst isHomogeneous (ua∙ (e .fst) (e .snd)) (isHomogeneousPath _ refl)
    where e = loop-fiber-equivalence (suc r) f

  looped-homogeneous : (t : TowerSix ℓ-zero) (r : ℕ) → Natural.HomogeneousLayers t → Natural.HomogeneousLayers (loop-tower r t)
  homogeneous₀ (looped-homogeneous t r H) = fiber-homogeneous (TowerSix.i₀ t) r (homogeneous₀ H)
  homogeneous₁ (looped-homogeneous t r H) = fiber-homogeneous (TowerSix.i₁ t) r (homogeneous₁ H)
  homogeneous₂ (looped-homogeneous t r H) = fiber-homogeneous (TowerSix.i₂ t) r (homogeneous₂ H)
  homogeneous₃ (looped-homogeneous t r H) = fiber-homogeneous (TowerSix.i₃ t) r (homogeneous₃ H)
  homogeneous₄ (looped-homogeneous t r H) = fiber-homogeneous (TowerSix.i₄ t) r (homogeneous₄ H)

module Window (base r w v : ℕ) (room : w ≤ base) (room' : v ≤ base + r) (narrow : v ≤ w) where
  private
    module S = Stages.Window base w room using (Tower)
    module T = Stages.Window (base + r) v room' using (Tower)
    module C = Compare.Window base r w v room room' narrow using (Map)
  module Towers {X Y : Pointed₀} (s : S.Tower 6 X) (t : T.Tower 6 Y) (u : X →∙ (Ω^ r) Y) where
    private
      module F = Real.SixLayerRealization (Six.Window.Selected.actual base w room s) using (earlyTower; lateTower)
      tgt = Six.Window.Selected.actual (base + r) v room' t
      module G = Real.SixLayerRealization tgt using (firstFive; earlyTower; lateTower)

    early : C.Map 6 s t u → TowerSixMap F.earlyTower (loop-tower r G.earlyTower)
    early (f , a , g , b , j , c , k , d , l , e , m , z , end) = record
      { on₀ = u ; on₁ = f ; on₂ = g ; on₃ = j ; on₄ = k ; on₅ = l
      ; square₀ = a ; square₁ = b ; square₂ = c ; square₃ = d ; square₄ = e }

    late : C.Map 6 s t u → TowerSixMap F.lateTower (loop-tower r G.lateTower)
    late (f , a , g , b , j , c , k , d , l , e , m , z , end) = record
      { on₀ = f ; on₁ = g ; on₂ = j ; on₃ = k ; on₄ = l ; on₅ = m
      ; square₀ = b ; square₁ = c ; square₂ = d ; square₃ = e ; square₄ = z }

    module On (map : C.Map 6 s t u) (n : ℕ) where
      module Early = Natural.Naturality (early map) (looped-homogeneous G.earlyTower r (Finite.realization-homogeneous G.firstFive)) n
        using (source-map; target-map; sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)
      module Late = Natural.Naturality (late map) (looped-homogeneous G.lateTower r (Finite.late-homogeneous tgt)) n
        using (sourceHomologyMap; targetHomologyMap; d₂-naturality-hom)
