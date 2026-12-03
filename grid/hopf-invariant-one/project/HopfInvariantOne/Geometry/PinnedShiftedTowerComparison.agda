{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.PinnedShiftedTowerComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.HomotopyLES as LES
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as C
import HopfInvariantOne.Geometry.TowerSecondaryWindow as Pin
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.ExactCouple.FiniteWindowNaturality as Maps
import HopfInvariantOne.Comparison.Homology as H

Agreement : {X Y : Pointed₀} (f : X →∙ Y) (n : ℕ) → Type₀
Agreement {Y = Y} f n = (x : LES.πAb (suc n) Y .fst) → LES.FiberLES.boundary f n .fst x ≡ C.Sequence.boundary f n .fst x

module Pair {X Y Z : Pointed₀} (f : X →∙ Y) (g : Y →∙ Z) (n : ℕ) (ok : Agreement f n) where
  private module F = LES.FiberLES g using (F; projection; projection-is-actual-map)
  point : (x : LES.πAb (suc n) F.F .fst) → LES.FiberLES.boundary f n .fst (F.projection (suc n) .fst x) ≡ Dual.Duality.relative-first-differential f g n .fst x
  point x = ok (F.projection (suc n) .fst x) ∙ cong (C.Sequence.boundary f n .fst) (funExt⁻ (F.projection-is-actual-map (suc n)) x)
    ∙ sym (C.relative-first-as-boundary-projection f g n x)

module Window (tower : Pin.TowerSix ℓ-zero) (n : ℕ) where
  open Pin.TowerSix tower
  module P = Pin.Window tower n using (window; source; target; geometric-d₂; module Differential)
  module S = Shift.Window tower n using (window; source; target; geometric-d₂; module Differential)
  module From (a : Agreement i₁ (2 + n)) (b : Agreement i₂ (suc n)) (c : Agreement i₃ (suc n)) (d : Agreement i₄ n) where
    source-map : H.ChainMap P.source S.source
    source-map .H.ChainMap.onIncoming = idGroupHom
    source-map .H.ChainMap.onMiddle = idGroupHom
    source-map .H.ChainMap.onOutgoing = idGroupHom
    source-map .H.ChainMap.incoming-square = Pair.point i₁ i₀ (2 + n) a
    source-map .H.ChainMap.outgoing-square = Pair.point i₂ i₁ (suc n) b
    target-map : H.ChainMap P.target S.target
    target-map .H.ChainMap.onIncoming = idGroupHom
    target-map .H.ChainMap.onMiddle = idGroupHom
    target-map .H.ChainMap.onOutgoing = idGroupHom
    target-map .H.ChainMap.incoming-square = Pair.point i₃ i₂ (suc n) c
    target-map .H.ChainMap.outgoing-square = Pair.point i₄ i₃ n d
    map : Maps.SecondaryWindowMap P.window S.window
    map .Maps.SecondaryWindowMap.source-map = source-map
    map .Maps.SecondaryWindowMap.target-map = target-map
    map .Maps.SecondaryWindowMap.onB = idGroupHom
    map .Maps.SecondaryWindowMap.onC = idGroupHom
    map .Maps.SecondaryWindowMap.boundary-square = funExt⁻ (LES.FiberLES.projection-is-actual-map i₁ (2 + n))
    map .Maps.SecondaryWindowMap.step-square _ = refl
    map .Maps.SecondaryWindowMap.layer-square = c
    map .Maps.SecondaryWindowMap.priorBoundary-square = funExt⁻ (LES.FiberLES.projection-is-actual-map i₂ (2 + n))
    map .Maps.SecondaryWindowMap.nextLayer-square = b
    module D = Maps.Induced map using (sourceHomologyMap; targetHomologyMap; d2-naturality-hom)
    source : AbGroupEquiv P.Differential.SH.Homology S.Differential.SH.Homology
    source = H.Induced.homology-equivalence source-map (λ _ p → p) (λ x → PT.∣ x , refl ∣₁) (λ x → PT.∣ x , refl ∣₁) (λ _ p → p)
    target : AbGroupEquiv P.Differential.TH.Homology S.Differential.TH.Homology
    target = H.Induced.homology-equivalence target-map (λ _ p → p) (λ x → PT.∣ x , refl ∣₁) (λ x → PT.∣ x , refl ∣₁) (λ _ p → p)
