{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.NativeLeftCocycleTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.LayerEvaluationDuality as D
import HopfInvariantOne.Geometry.EvaluationBilinearity as Linear
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.ShiftedTowerWindow as Shift
import HopfInvariantOne.Geometry.StaircaseMixedArmCupRead as Arm
import HopfInvariantOne.Geometry.LoopSmashExternalCupEvaluation as Smash
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Join

module Window (tower : TowerSix ℓ-zero) (n : ℕ) where
  private
    module U = TowerSix tower
    module Q = Shift.Window.Differential tower n using (module TH)
    module F = D.Duality U.i₃ U.i₂
    k = suc n
    module G = AbGroupStr (ℤ/2 .snd)

  module Test (u : coHomRed (3 + k) ℤ/2 (PointedArrow.Cofiber U.i₃)) where
    Closed = F.H.differential (3 + k) .fst u ≡ 0ₕ∙ (4 + k)
    SphericallyClosed = (a : πAb (suc k) (fiber∙ U.i₂) .fst) →
      D.relative-evaluation (suc k) U.i₂ (F.H.differential (3 + k) .fst u) .fst a ≡ fzero
    private read = D.relative-evaluation k U.i₃ u

    -- Cohomological closedness makes evaluation vanish on every actual
    -- incoming relative boundary in the dual homotopy complex.
    on-spheres : Closed → SphericallyClosed
    on-spheres closed a = cong (λ v → D.relative-evaluation (suc k) U.i₂ v .fst a) closed
      ∙ Linear.Pairing.evaluation-zero (2 + k) (D.relative-to-cofiber (suc k) U.i₂ .fst a)

    boundary-zero : SphericallyClosed → (a : πAb (suc k) (fiber∙ U.i₂) .fst) →
      read .fst (F.relative-first-differential k .fst a) ≡ fzero
    boundary-zero spherical a = sym (F.differential-evaluation-duality k u a) ∙ spherical a

    class-zero : SphericallyClosed → (c : Q.TH.Cycles .fst) → Q.TH.class c ≡ Q.TH.Hg.0g →
      read .fst (c .fst) ≡ fzero
    class-zero closed c z = PT.rec (G.is-set _ _)
      (λ { (a , da) → cong (λ t → read .fst (t .fst)) (sym da) ∙ boundary-zero closed a })
      (Q.TH.class-zero→image c z)

module At (X Y : Pointed₀) {A B : Type₀} (f : typ X → A) (g : typ Y → B)
  (tower : TowerSix ℓ-zero) where
  private
    module U = TowerSix tower
    module J = Join.Construction X Y f g using (module N)
    high = U.i₃ ∘∙ U.i₄
  module Corner (m : J.N.P →∙ U.X₃) (h : J.N.Kar →∙ U.X₅)
    (square : m ∘∙ J.N.k ≡ high ∘∙ h)
    (conn : isConnected 3 (typ (fiber∙ high))) (hom : isHomogeneous (fiber∙ U.i₃)) where
    private module C = Arm.At.Corner X Y f g tower m h square conn hom using (module C; module On)
    module On (p q : ℕ) (x : πAb p J.N.F .fst) (y : πAb q J.N.G .fst) where
      private
        n = suc (p + q)
        module Q = Shift.Window.Differential tower n using (module TH)
        module P = C.C.On p q x y using (left)
        module M = C.C.Mixed.On p q x y using (x₀)
        module E = Eval.Evaluation ℤ/2 (p + (2 + q)) using (evaluate)
      module With (u : coHomRed (4 + n) ℤ/2 (PointedArrow.Cofiber U.i₃)) where
        private
          module T = Window.Test tower n u using (Closed; SphericallyClosed; on-spheres; class-zero)
          module L = C.On.Test p q x y u using (left-class; left-reads)
        open T public using (Closed; SphericallyClosed)
        coefficient = E.evaluate L.left-class .fst (Smash.At.loop-product p q X J.N.G M.x₀ y)

        -- Only this coefficient of the pulled-back class is used.
        vanishes-on-spheres : SphericallyClosed → Q.TH.class P.left ≡ Q.TH.Hg.0g → coefficient ≡ fzero
        vanishes-on-spheres spherical eq = sym L.left-reads ∙ T.class-zero spherical P.left eq

        vanishes : Closed → Q.TH.class P.left ≡ Q.TH.Hg.0g → coefficient ≡ fzero
        vanishes closed = vanishes-on-spheres (T.on-spheres closed)
