{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SlantedCappedAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Transport using (subst⁻; subst⁻Subst)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Algebra.MilnorBigraded as Milnor
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Tower
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Six
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Continuation.CanonicalProductSphereWindow as Window
import HopfInvariantOne.Continuation.FiniteSphereBarPrefix as Rows
import HopfInvariantOne.Continuation.CanonicalSphereExternalRows as Factor
import HopfInvariantOne.Continuation.SlantedWangBarRows as Slanted
import HopfInvariantOne.Continuation.SlantedWangAugmentation as Geometric
import HopfInvariantOne.Continuation.CappedSphereHeadOrientation as Algebraic
import HopfInvariantOne.Continuation.CappedNativeSpherePrefix as Capped
import HopfInvariantOne.Continuation.SphereWeightAugmentation as Weight
import HopfInvariantOne.Continuation.SphereTopBit as Bit

module At (b c w h R : ℕ) (fits : w ≤ suc b) (fits′ : w ≤ suc c) (restores : h + R ≡ b)
  (small : w ≤ h) (range : Grading.Cutoffs)
  (s : Canonical.Factor.Continuation (suc b) w fits) (t : Canonical.Factor.Continuation (suc c) w fits′)
  (β : Milnor.Cohomology.Cycles R 0 .fst) where
  private
    P = 8 + b
    p = b + (7 + suc c)
    u = suc p
    k = 4 + (c + R)
    q = 3 + k
    module F = Canonical.Factor.On (suc b) w fits s using (X; step)
    module G = Canonical.Factor.On (suc c) w fits′ t using (X; step)
    module W = Window.At (suc b) (suc c) w fits fits′ using (module Into; room)
    module T = Factor.At c w fits′ range t using (module With; Comparison)
    module B = Bar.In range using (B)
    L : Six.Window.SphereTower (suc b) w fits
    L = Tower.Window.At.first (suc b) w fits 5 , s
    module C = Capped.At b h R w restores fits small range L (β .fst) (β .snd) using (ample; Comparison; module From)
    module S = Slanted.At b c w h R fits fits′ restores C.ample range s t using (module Into)
    module E = Geometric.At b c w h R fits fits′ restores C.ample range s t using (module Into)
    split = cong (7 +_) restores
    module O = Algebraic.At b w R (7 + h) fits (≤-trans small ≤SumRight) split range L (β .fst) using (module From)
    module U = Gen.Top P
    module V = Gen.Top q
    module N = Reps.At {ℓ-zero} (suc k)
    g : G.X 2 →∙ G.X 1
    g = G.step 1
    l = PointedArrow.quotient (F.step 0)
    K : ℕ → Type₀
    K n = coHomRed (suc n) ℤ/2 (F.X 0)
    χ = Grading.In.At.comparison range 1 R .fst .fst (β .fst)
  module Into (tower : Six.Window.SphereTower u w W.room) where
    private
      module V₀ = W.Into s t tower using (OrientedExtension)
      module T₀ = Rows.At p w W.room range tower using (Comparison)
      module U₀ = S.Into tower using (module From)
      module T′ = E.Into tower using (module From)
    module From (e : V₀.OrientedExtension) (v : T₀.Comparison) (right : T.Comparison) (left : C.Comparison)
      (x : πAb k (fiber∙ g) .fst) (z : πAb k (G.X 3) .fst)
      (lifted : πAbMap k (Fiber.projection g) .fst x ≡ πAbMap k (G.step 2) .fst z) (ghost : Kills (G.step 2) (2 + k))
      (y : S₊∙ q →∙ PointedArrow.Cofiber g) (rep : N.cl y ≡ D.relative-to-cofiber k g .fst x) where
      private
        module A = U₀.From e v y using (v₀)
        module Z = C.From left using (row0)
        module O′ = O.From left using (oriented)
        Args : ℕ → Type₀
        Args r = (r ≤ w) × (B.B r 1 .fst)
        geo alg : (r : ℕ) → Args r → K ((7 + h) + r)
        geo r (ok , a) = coHomFun∙ (8 + (h + r)) l (A.v₀ r ok .fst a)
        alg r (ok , a) = coHomFun∙ (8 + (h + r)) l (Z.row0 r ok .fst a)
        module All = Weight.At.Compare b h R restores Args geo alg
      abstract
        agrees : ((ok : R ≤ w) (a : B.B R 1 .fst) → χ .fst a ≡ binary .fst .fst (V.read (coHomFun∙ q y (T.With.unit right 1 R ok .fst a)))) →
          (r : ℕ) (ok : r ≤ w) (a : B.B r 1 .fst) → geo r (ok , a) ≡ alg r (ok , a)
        agrees character r ok a = All.all top r (ok , a)
          where
          top : All.AtWeight R
          top (bnd , c₀) = sym (subst⁻Subst K split (geo R (bnd , c₀))) ∙ cong (subst⁻ K split)
            (Bit.At.reads P _ (χ .fst c₀) (character bnd c₀ ∙ sym (cong (binary .fst .fst)
              (T′.From.top e v right bnd x z lifted ghost y rep c₀))) ∙ sym (O′.oriented bnd c₀))
            ∙ subst⁻Subst K split (alg R (bnd , c₀))
