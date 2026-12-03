{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SlantedWangAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.CanonicalSphereExternalRows as Factor
import HopfInvariantOne.Continuation.CanonicalSuspendedBarPair as Pair
import HopfInvariantOne.Continuation.StaircaseCartesianSlotInclusion as Slot
import HopfInvariantOne.Continuation.SphereBarRowsAlongMap as Pull
import HopfInvariantOne.Continuation.RightAxisTower as Axis
import HopfInvariantOne.Continuation.CanonicalGlobalHeadRead as Global
import HopfInvariantOne.Continuation.SlantedWangBarRows as Slanted
import HopfInvariantOne.Continuation.TopWeightSlant as Align

module At (b c w h R : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (restores : h + R ≡ b)
  (room : w ≤ 3 + h) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′) where
  private
    P = 8 + b
    p = b + (7 + suc c)
    u = suc p
    k = 4 + (c + R)
    q = 3 + k
    module F = Canonical.Factor.On (suc b) w fits s using (X; step)
    module G = Canonical.Factor.On (suc c) w fits′ t using (X; step)
    module W = Window.At (suc b) (suc c) w fits fits′ using (module Into; room)
    module C = Pair.At b c w fits fits′ range s t using (grade)
    module A = Axis.At F.X G.X F.step G.step 0 0 using (Y; step)
    module I = Slot.At F.X G.X F.step G.step using (one; layer)
    module S = Slanted.At b c w h R fits fits′ restores room range s t using (module Into)
    module T = Factor.At c w fits′ range t using (module With; Comparison)
    module B = Bar.In range R using (B)
    g : G.X 2 →∙ G.X 1
    g = G.step 1
    l = PointedArrow.quotient (F.step 0)
    Z = I.layer 1 0 0
    Y = F.X 0
    K : ℕ → Type₀
    K n = coHomRed (suc n) ℤ/2 Y
    at-top = cong (7 +_) restores
    target : (5 + u) + R ≡ (7 + b) + q
    target = solveℕ!
    module N = Reps.At {ℓ-zero} (suc k)
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module V = W.Into s t tower using (OrientedExtension)
      module T₀ = Rows.At p w W.room range tower using (Comparison)
      module P₀ = Pull.At A.Y A.step p w W.room range tower using (module Along)
      module J = Global.At.Into b c w fits fits′ range s t tower using (module From)
      module U = S.Into tower using (module From)
    module From (e : V.OrientedExtension) (v : T₀.Comparison) (right : T.Comparison) (ok : R ≤ w)
      (x : πAb k (fiber∙ g) .fst) (z : πAb k (G.X 3) .fst)
      (lifted : πAbMap k (Fiber.projection g) .fst x ≡ πAbMap k (G.step 2) .fst z) (ghost : Kills (G.step 2) (2 + k))
      (y : S₊∙ q →∙ PointedArrow.Cofiber g) (rep : N.cl y ≡ D.relative-to-cofiber k g .fst x) where
      private
        module V₀ = U.From e v y using (v₀; module Head)
        module U₀ = P₀.Along (e .fst) v using (prefix)
        module Compare = J.From.On e v right R ok x z lifted ghost y rep
        module L = Align.At l (I.one 0) q y
        raw : B.B 1 .fst → coHomRed (6 + (u + R)) ℤ/2 Z
        raw a = (U₀.prefix .snd .snd .snd .snd .fst) R ok .fst a
        aug : B.B 1 .fst → K ((7 + h) + R)
        aug a = coHomFun∙ (8 + (h + R)) l (V₀.v₀ R ok .fst a)
      abstract
        top : (a : B.B 1 .fst) →
          Gen.Top.read P (subst K at-top (aug a)) ≡ Gen.Top.read q (coHomFun∙ q y (T.With.unit right 1 R ok .fst a))
        top a = cong (Gen.Top.read P) (L.align (V₀.Head.fits R) at-top target (raw a))
          ∙ cong (λ j → Gen.Top.read P (L.at-weight (7 + b) (subst (λ n → coHomRed n ℤ/2 Z) j (raw a))))
            (isSetℕ _ _ (cong suc target) (sym (C.grade R)))
          ∙ Compare.agrees a
