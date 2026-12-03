{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LongIntervalSecondary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose; map-compose-path)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.FiberSquareNaturality as F
import HopfInvariantOne.Geometry.ShiftedCanonicalLES as LES
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Window
import HopfInvariantOne.ExactCouple.FiniteWindow as Page

-- An element of the actual length-two interval gives its own lift in
-- the exact couple. Project its long relative boundary back to the next
-- single interval to compute d₂, including its sign and loop shift.
module At (tower : TowerSix ℓ-zero) (n : ℕ) where
  open TowerSix tower
  module W = Window.Window tower n using (window; geometric-d₂; module Differential)
  module P = W.Differential
  private module S = Page.SecondaryWindow W.window
  low = i₁ ∘∙ i₂
  high = i₃ ∘∙ i₄
  a = 2 + n
  b = suc n
  long = D.Duality.relative-first-differential high low b
  shorten-low = πAbMap a (F.pre-fiber i₁ i₂)
  shorten-high = πAbMap b (F.pre-fiber i₃ i₄)
  private
    step-square : {X Y Z : Pointed₀} (g : Y →∙ Z) (f : X →∙ Y) (d : ℕ) (x : πAb d (fiber∙ (g ∘∙ f)) .fst) →
      πAbMap d f .fst (πAbMap d (F.projection (g ∘∙ f)) .fst x) ≡
      πAbMap d (F.projection g) .fst (πAbMap d (F.pre-fiber g f) .fst x)
    step-square g f d x = sym (map-compose d f (F.projection (g ∘∙ f)) x)
      ∙ cong (λ h → πAbMap d h .fst x) (sym (F.pre-projection g f))
      ∙ map-compose d (F.projection g) (F.pre-fiber g f) x
  module Source (z : πAb a (fiber∙ low) .fst) where
    representative = πAbMap a (F.projection low) .fst z
    lift-square = step-square i₁ i₂ a z
    cycle = P.cycle-from-lift (shorten-low .fst z) representative lift-square
    class = P.SH.class cycle
  target-cycle : πAb b (fiber∙ high) .fst → P.TH.Cycles .fst
  target-cycle z = shorten-high .fst z ,
    (LES.relative-first-as-boundary-projection i₄ i₃ n (shorten-high .fst z)
     ∙ cong (LES.Sequence.boundary i₄ n .fst) (sym (step-square i₃ i₄ b z))
     ∙ LES.Sequence.boundary-forward-zero i₄ n (πAbMap b (F.projection high) .fst z))
  abstract
    computes : isHomogeneous (fiber∙ i₃) → (z : πAb a (fiber∙ low) .fst) →
      W.geometric-d₂ .fst (Source.class z) ≡ P.TH.class (target-cycle (long .fst z))
    computes h z = P.d2-compute (Source.cycle z) (Source.representative z) (Source.lift-square z)
      ∙ cong P.TH.class (P.TH.cycle≡ (sym natural))
      where
      shift : πAb b (Ω X₃) .fst
      shift = invEq (homotopy-loop-shift-one b X₃ .fst) (Source.representative z)
      natural : shorten-high .fst (long .fst z) ≡ S.layer .fst (Source.representative z)
      natural = cong (shorten-high .fst) (LES.relative-first-as-boundary-projection high low b z)
        ∙ map-compose-path b (F.pre-fiber i₃ i₄) (F.boundary high) (F.boundary i₃)
          (→∙Homogeneous≡ h (funExt (F.pre-boundary-point i₃ i₄))) shift
