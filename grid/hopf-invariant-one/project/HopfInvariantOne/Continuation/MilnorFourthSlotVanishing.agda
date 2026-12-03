{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.MilnorFourthSlotVanishing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorProjection as MP
import HopfInvariantOne.Algebra.MilnorCoassociativity as Degree
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.StrictIntervalCycleLifts as Strict
import HopfInvariantOne.Geometry.StrictStaircaseLengthTwoCorner as Corner
import HopfInvariantOne.Geometry.LayerEvaluationDuality as Dual
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Continuation.SphericalStrictLiftRegrade as Lift
import HopfInvariantOne.Continuation.DyadicStrictSphereTrack as Track
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.SlantedWangBarRows as Slanted
import HopfInvariantOne.Continuation.CanonicalFourthSlantRead as Native

module At (b c w h j : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (room : w ≤ 3 + h)
  (range : Grading.Cutoffs) (s : Canonical.Factor.Continuation (suc b) w fits)
  (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    r = CF.twoPower j
    R = MP.twoPower j
    q = 4 + (c + r)
    base = b + (7 + suc c)
    u = suc base
    module F = Canonical.Factor.On (suc b) w fits s using (X; step)
    module G = Canonical.Factor.On (suc c) w fits′ t using (X; step)
    module J = Corner.At F.X (λ j → G.X (suc j)) F.step (λ j → G.step (suc j)) 1 0 using (module N)
    module W = Window.At (suc b) (suc c) w fits fits′ using (room; module Into)
    vR : Six.Window.SphereTower (suc c) w fits′
    vR = Sphere.Window.At.first (suc c) w fits′ 5 , t
    module RR = Real.SixLayerRealization (Six.Window.Selected.actual (suc c) w fits′ vR) using (earlyTower)
    module StrictLift = Lift.At RR.earlyTower using (Cycles; Lift)
    X = PointedArrow.Cofiber (F.step 3)
    Y = PointedArrow.Cofiber (G.step 1)
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module T = Rows.At base w W.room range tower using (Comparison)
      module N = W.Into s t tower using (OrientedExtension)
    module From (e : N.OrientedExtension) (choice : T.Comparison) (d : ℕ) (within : d ≤ w)
      (z : Bar.In.B range d 4 .fst) (cycle : Bar.In.boundary range d 3 .fst z ≡ AbGroupStr.0g (Bar.In.B range d 3 .snd))
      (p : ℕ) (a : 3 + (h + d) ≡ p) (e₀ : 4 + (base + d) ≡ 3 + ((2 + p) + q)) where
      private
        module Ev = Eval.Evaluation ℤ/2 p using (evaluate)
        γ = 2 + (c + r)
        module Row (i : ℕ) (restore : h + i ≡ b) (y : S₊∙ (7 + (c + i)) →∙ Y) where
          private module Z = Slanted.At.Into.From b c w h i fits fits′ restore room range s t tower e choice y using (v₃)
          value = subst (λ k → coHomRed (2 + k) ℤ/2 X) a (Z.v₃ d within .fst z)
      module Of (native : StrictLift.Cycles γ) (σ : StrictLift.Lift γ native)
        (restore : h + R ≡ b) (hf : isHomogeneous (fiber∙ (G.step 2))) (hg : isHomogeneous (fiber∙ (G.step 1)))
        (x : πAb p J.N.J.FiberF .fst) (y : πAb q J.N.J.FiberG .fst) (v : πAb q (G.X 4) .fst)
        (read : πAbMap q (Strict.At.read (G.step 2) (G.step 1) hf q) .fst y ≡ native .fst)
        (lifted : πAbMap q (Fiber.projection (Strict.At.strict (G.step 2) (G.step 1) hf q)) .fst y ≡ πAbMap q (G.step 3) .fst v)
        (ghost : Kills (G.step 3) (2 + q)) where
        private
          module Ch = Track.At.From RR.earlyTower c j native σ using (module Original; module Chosen; carry)
          r₀ : h + r ≡ b
          r₀ = cong (h +_) (sym (Degree.twoPower-agrees j)) ∙ restore
          module V = Native.At.Into.From.On.Degree.On b c w h r fits fits′ r₀ room range s t
            tower e choice Ch.Original.sphere d within z p a e₀ hf hg x y v lifted ghost using (absolute; quotient-absolute; Zero; vanishes)
          value : (i : ℕ) (y : S₊∙ (7 + (c + i)) →∙ Y) (ε : h + i ≡ b) → ℤ/2 .fst
          value i y ε = Ev.evaluate (Row.value i ε y) .fst V.quotient-absolute
          predicate : (i : ℕ) → (S₊∙ (7 + (c + i)) →∙ Y) → Type₀
          predicate i y = (ε : h + i ≡ b) → value i y ε ≡ fzero
          original : V.Zero → predicate r Ch.Original.sphere
          original zero ε = subst (λ k → value r Ch.Original.sphere k ≡ fzero)
            (isSetℕ _ _ r₀ ε) (V.vanishes (Ch.Original.represents ∙ cong (Dual.relative-to-cofiber q (G.step 1) .fst) (sym read)) cycle zero)
        open V public using (absolute; quotient-absolute; Zero)
        module Chosen = Ch.Chosen
        abstract
          vanishes : Zero → Ev.evaluate (Row.value R restore Chosen.sphere) .fst quotient-absolute ≡ fzero
          vanishes zero = Ch.carry predicate (original zero) restore
