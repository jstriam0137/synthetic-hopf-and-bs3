{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SlantedCappedRowComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤SumLeft)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Algebra.MilnorBigraded as Milnor
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Ev
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.CappedNativeSpherePrefix as Capped
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.ShiftedBarHomotopy as H
import HopfInvariantOne.Continuation.SlantedWangBarRows as Slanted
import HopfInvariantOne.Continuation.SphericalFourRowComparison as Compare

module At (b c w h R : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (restores : h + R ≡ b) (small : w ≤ h)
  (range : Grading.Cutoffs) (s : Canonical.Factor.Continuation (suc b) w fits)
  (t : Canonical.Factor.Continuation (suc c) w fits′) (β : Milnor.Cohomology.Cycles R 0 .fst) where
  private
    p = b + (7 + suc c)
    u = suc p
    q = 7 + (c + R)
    module F = Canonical.Factor.On (suc b) w fits s using (X; step)
    module G = Canonical.Factor.On (suc c) w fits′ t using (X; step)
    module W = Window.At (suc b) (suc c) w fits fits′ using (module Into; room)
    left-tower : Six.Window.SphereTower (suc b) w fits
    left-tower = Tower.Window.At.first (suc b) w fits 5 , s
    module C = Capped.At b h R w restores fits small range left-tower (β .fst) (β .snd) using (ample; Comparison; module From)
    room = C.ample
    module S = Slanted.At b c w h R fits fits′ restores room range s t using (module Into)
    module M = H.At F.X F.step range w 1 using (up; Law; Lower)
    below : h ≤ b
    below = subst (h ≤_) restores (≤SumLeft {n = h} {k = R})
    module P = Compare.At b w h fits room below s range using (module Rows)
    module B (r : ℕ) = Bar.In range r using (B; boundary)
    ε = PointedArrow.quotient (F.step 3)
    X = PointedArrow.Cofiber (F.step 3)
    H′ : ℕ → Type₀
    H′ n = coHomRed (2 + n) ℤ/2 X
    aug = PointedArrow.quotient (F.step 0)
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module V = W.Into s t tower using (OrientedExtension)
      module T = Rows.At p w W.room range tower using (Comparison)
      module Z = S.Into tower using (module From)
    module From (e : V.OrientedExtension) (v : T.Comparison) (y : S₊∙ q →∙ PointedArrow.Cofiber (G.step 1))
      (left : C.Comparison) where
      private
        module L = Z.From e v y using (v₀; v₁; v₂; v₃)
        module A = C.From left using (row0; row3; prefix)
      Augmentation = (r : ℕ) (ok : r ≤ w) (a : B.B r 1 .fst) →
        coHomFun∙ (8 + (h + r)) aug (L.v₀ r ok .fst a) ≡ coHomFun∙ (8 + (h + r)) aug (A.row0 r ok .fst a)
      module With (l₂ : M.Law 2 (3 + h) room L.v₂ L.v₃) (l₁ : M.Law 1 (4 + h) (M.up room) L.v₁ L.v₂)
        (l₀ : M.Law 0 (5 + h) (M.up (M.up room)) L.v₀ L.v₁) (same : Augmentation) where
        private
          geometric : M.Lower 3 (3 + h) room L.v₃
          geometric = L.v₂ , l₂ , L.v₁ , l₁ , L.v₀ , l₀ , tt
          algebraic : M.Lower 3 (3 + h) room A.row3
          algebraic = A.prefix
          module E = P.Rows L.v₃ A.row3 geometric algebraic same using (module On)
        abstract
          agrees : (d : ℕ) (ok : d ≤ w) (m : ℕ) (grade : 3 + (h + d) ≡ m)
            (x : πAb m (F.X 3) .fst) (a : B.B d 4 .fst)
            (closed : B.boundary d 3 .fst a ≡ AbGroupStr.0g (B.B d 3 .snd)) →
            Ev.Evaluation.evaluate ℤ/2 m (subst H′ grade (L.v₃ d ok .fst a)) .fst (πAbMap m ε .fst x)
            ≡ Ev.Evaluation.evaluate ℤ/2 m (subst H′ grade (A.row3 d ok .fst a)) .fst (πAbMap m ε .fst x)
          agrees d ok m grade x = E.On.agrees d ok m grade x
