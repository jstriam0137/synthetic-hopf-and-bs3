{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderPackedSixMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-refl)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.CanonicalLoopedCutoffTower as Comparison
open import Cubical.Homotopy.Loopspace using (Ω^_)
import HopfInvariantOne.Geometry.CanonicalLoopedCutoffNaturality as Loop
import HopfInvariantOne.Geometry.CanonicalTowerLoopShift as LoopTower
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Win
import HopfInvariantOne.Geometry.FiniteEMIteratedSecondaryShift as Finite
import HopfInvariantOne.Geometry.IteratedHeterogeneousSecondaryShift as Raise
import HopfInvariantOne.Geometry.LoopedCofiberSuspendedPairing as Pair
import HopfInvariantOne.ExactCouple.FiniteWindowNaturality as Map
import HopfInvariantOne.Continuation.ReaderHomologyRegrade as Regrade
import HopfInvariantOne.Continuation.ReaderWindowShift as Shift
import HopfInvariantOne.Comparison.Homology as H
open import HopfInvariantOne.Continuation.ReaderCycleTransfer using (Transfer)

abstract
  target-degree : (b r t : ℕ) → (b + r) + t ≡ r + (b + t)
  target-degree b r t = cong (_+ t) (+-comm b r) ∙ sym (+-assoc r b t)

module At (b r w v : ℕ) (room : w ≤ b) (small : v ≤ b + r) (fits : v ≤ w) where
  private module Comparison′ = Comparison.Window b r w v room small fits using (Map)
  module On {X Y : Pointed₀} (W : Stages.Window.Tower b w room 6 X) (V : Stages.Window.Tower (b + r) v small 6 Y)
    (u : X →∙ (Ω^ r) Y) (m : Comparison′.Map 6 W V u) (t : ℕ) where
    private
      n = b + t
      m₂ = m .snd .snd .snd .snd
      m₃ = m₂ .snd .snd
      module A = Real.SixLayerRealization (Six.Window.Selected.actual b w room W) using (earlyTower)
      module B = Real.SixLayerRealization (Six.Window.Selected.actual (b + r) v small V) using (earlyTower; firstFive)
      module TT = TowerSix B.earlyTower
      f = TowerSix.i₃ A.earlyTower
      g = TT.i₃
      Π : ℕ → Type₀
      Π n = πAb n (fiber∙ g) .fst
      module L = Win.Window A.earlyTower n using (target)
      module I = Win.Window (LoopTower.loop-tower r B.earlyTower) n using (target)
      module R (n : ℕ) = Win.Window B.earlyTower n using (target)
      module D = Loop.Window.Towers.On.Early b r w v room small fits W V u m n using (target-map)
      steps = Finite.At.chosen-steps B.firstFive r n
      upper = Map.SecondaryWindowMap.target-map (Raise.At.build B.earlyTower r n steps)
      module C′ = Regrade.At L.target I.target R.target D.target-map (r + n) upper
      module P = Pair.At f g r (m₃ .fst) (m₂ .fst) (m₃ .snd .fst) (suc n) using (induced-relative)
      module V′ = C′.To (sym (target-degree b r t))
      module Dom = H.Construction L.target using (Cycles)
    open C′ public using (actual; module Read)
    open V′ public using (map; on-cycles; on-class)
    abstract
      middle : (p : r + (suc n) ≡ suc ((b + r) + t)) (z : Dom.Cycles .fst) →
        subst Π p (P.induced-relative (z .fst)) ≡ on-cycles z .fst
      middle p z = sym (V′.on-middle z
        ∙ cong (subst (λ d → Π (suc d)) (sym (target-degree b r t))) (Shift.At.Target.computes B.earlyTower r n steps
          (H.ChainMap.onMiddle D.target-map .fst (z .fst)))
        ∙ Regrade.parallel-cast Π (+-suc r n) (cong suc (sym (target-degree b r t))) p (P.induced-relative (z .fst)))

      transfer : (p : r + suc n ≡ suc ((b + r) + t)) → Transfer L.target (R.target ((b + r) + t))
      Transfer.map (transfer p) = map
      Transfer.cycles (transfer p) = on-cycles
      Transfer.classes (transfer p) = on-class
      Transfer.action (transfer p) x = subst Π p (P.induced-relative x)
      Transfer.middle (transfer p) = middle p
      transfer-map : ∀ p → Transfer.map (transfer p) ≡ map
      transfer-map p = refl
      transfer-action : ∀ p x → Transfer.action (transfer p) x ≡ subst Π p (P.induced-relative x)
      transfer-action p x = refl
