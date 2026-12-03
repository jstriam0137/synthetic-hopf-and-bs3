{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalFourthSlantRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Strict
import HopfInvariantOne.Geometry.StrictStaircaseLengthTwoCorner as Corner
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.ProductVerticalConvolution as Vertical
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.FiveLayerBarPullback as Pull
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.CanonicalNativeLeftSlot as NativeSlot
import HopfInvariantOne.Continuation.SlantedWangBarRows as Slanted
import HopfInvariantOne.Continuation.NativeTensorBarGrade as Grade
import HopfInvariantOne.Continuation.SphericalSlantBarGrade as Regrade
import HopfInvariantOne.Continuation.FourthBarSphericalClosed as Closed

module At (b c w h R : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (restores : h + R ≡ b)
  (room : w ≤ 3 + h) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    base = b + (7 + suc c)
    u = suc base
    q = 4 + (c + R)
    Q = 3 + q
    module F = Canonical.Factor.On (suc b) w fits s using (X; step)
    module G = Canonical.Factor.On (suc c) w fits′ t using (X; step)
    module W = Window.At (suc b) (suc c) w fits fits′ using (room; module Into)
    module V = Vertical.At (suc b) (suc c) u w fits fits′ W.room s t using (C; d)
    module S = Slot.At F.X G.X F.step G.step using (layer; CF; CG; slant)
    module J = Corner.At F.X (λ j → G.X (suc j)) F.step (λ j → G.step (suc j)) 1 0 using (module N)
    H : Pointed₀ → ℕ → Type₀
    H X k = coHomRed k ℤ/2 X
    Y = S.layer 4 0 0
    A = S.CF 3
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module T = Rows.At base w W.room range tower using (Comparison; module From)
      module N = W.Into s t tower using (OrientedExtension)
      module L = NativeSlot.At.Target (suc b) (suc c) w fits fits′ s t tower using (module Along)
      module C = Six.Window.Selected u w W.room tower using (actual)
      module D = Real.SixLayerRealization C.actual using (earlyTower)
      module Z = Slanted.At.Into b c w h R fits fits′ restores room range s t tower using (module From)
    module From (e : N.OrientedExtension) (choice : T.Comparison) (β : S₊∙ Q →∙ S.CG 1) where
      private
        module Raw = T.From.V choice using (v4)
        module P = Pull.At.Into V.C V.d D.earlyTower (e .fst) range w using (module A₄)
        module Ep = L.Along.Endpoint e using (module Degree)
        module Row = Z.From e choice β using (module Third; v₃)
        slant : (k : ℕ) → H Y ((2 + k) + Q) → H A (2 + k)
        slant k = S.slant 3 (2 + k) Q β .fst
        module Change = Regrade.At (H Y) (λ k → H A (2 + k)) (λ k → (2 + k) + Q) slant using (change)
      module On (d : ℕ) (within : d ≤ w) (z : Bar.In.B range d 4 .fst) where
        private
          k = 3 + (h + d)
          E = 4 + (base + d)
          value = Raw.v4 d within .fst z
          layer = coHomFun∙ E P.A₄.map value
          fits₀ = cong suc (Row.Third.fits d)
        module Degree (p : ℕ) (a : k ≡ p) (e₀ : E ≡ 3 + ((2 + p) + q)) where
          test = subst (H _) e₀ value
          module Native = Ep.Degree p q test
          private
            tgt = cong (λ j → (2 + j) + Q) a
            fits₁ = fits₀ ∙ tgt
            module R = Grade.At P.A₄.map p q E using (pull)
          abstract
            computes : slant p Native.layer ≡ subst (λ j → H A (2 + j)) a (Row.v₃ d within .fst z)
            computes = cong (slant p) (R.pull value e₀ fits₁) ∙ Change.change a fits₀ fits₁ layer
          module On (hf : isHomogeneous (fiber∙ (G.step 2))) (hg : isHomogeneous (fiber∙ (G.step 1)))
            (x : πAb p J.N.J.FiberF .fst) (y : πAb q J.N.J.FiberG .fst) (v : πAb q (G.X 4) .fst)
            (lifted : πAbMap q (Fiber.projection (Strict.At.strict (G.step 2) (G.step 1) hf q)) .fst y
                    ≡ πAbMap q (G.step 3) .fst v) (ghost : Kills (G.step 3) (2 + q)) where
            private
              module U = Native.On hf hg x y v lifted ghost using (absolute; quotient-absolute; Zero; module ReadAlong)
              module Long = Strict.At (G.step 2) (G.step 1) hf q using (read)
              module B = Bar.In range d using (B; boundary)
              module Bound = Closed.At.From base w W.room range tower choice d within using (closed)
              module Ev = Eval.Evaluation ℤ/2 p using (evaluate)
            open U public using (absolute; quotient-absolute; Zero)
            abstract
              vanishes : Reps.At.cl (suc q) β ≡ Dual.relative-to-cofiber q (G.step 1) .fst (πAbMap q Long.read .fst y) →
                B.boundary 3 .fst z ≡ AbGroupStr.0g (B.B 3 .snd) → Zero →
                Ev.evaluate (subst (λ j → H A (2 + j)) a (Row.v₃ d within .fst z)) .fst quotient-absolute ≡ fzero
              vanishes represents cycle = U.ReadAlong.vanishes β represents _ computes (Bound.closed z cycle (suc (p + q)) e₀)
