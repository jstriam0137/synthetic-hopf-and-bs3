{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SquareObstruction where

-- For K ≥ 1 and n ≥ K + 2, detecting Sq^K in degree 2n on
-- Ω^K of the cofiber of S^(2(n+K)−1) → S^(n+K) precludes the
-- attaching map from being a K-fold suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.HITs.Pushout using (cofib∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; flipΩPath)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyPuppe using (module CofiberTerm; module SuspensionTerm)
open import HopfInvariantOne.Geometry.SphereInitialEMStage using (module Initial)
open import HopfInvariantOne.Geometry.InitialCoordinateParity using (module Sphere)
open import SuspensionComposition using (S; iterate)
open import IteratedCounit using (Ω⁺)
open import IteratedSquareTest using (from-thin; Onto)
open import ThinCohomology using (Thin)
open import TripleLoopSquare using (Detected)
import LoopAttachmentColumn
import IteratedConeObstruction
import FourCell
open IsGroupHom

private
  abstract
    loops : (k : ℕ) (X : Pointed₀) → (Ω^ k) X ≡ Ω⁺ k X
    loops zero X = refl
    loops (suc k) X = flipΩPath k ∙ loops k (Ω X)

module At (q a : ℕ) where
  K = suc q
  private module Col = LoopAttachmentColumn.At K a using (module Attachment; module Range)
  open Col.Range using (v; n; t; b; z)
  m = v K
  D = K + suc t
  M = K + m
  N = n + n

  module For (w : S M →∙ S D) where
    C = cofib∙ (fst w)
    private module Test = IteratedConeObstruction.At m (suc t) K N K w using (module Q; blocked)
    module A = Sphere M
    module P = SuspensionTerm w ℤ/2 (2 + M)
      using (kernel-connecting-image-suspended; suspended-restriction)
    module F = CofiberTerm w ℤ/2 (2 + M) using (connecting-pullback)
    module B = Col.Attachment w using (X; loops)
    private
      class = ∣ A.I.fundamental ∣₂
      top = fst F.connecting-pullback class

      abstract
        gap : (x : coHomRed z ℤ/2 C) → x ≡ 0ₕ∙ z
        gap = FourCell.At.gap w b
          (Initial.other-degree M m (<→≢ {n = b} {m = suc M} (q , solveℕ!)))
          (Initial.other-degree D b (λ p →
            <→≢ {n = suc D} {m = z} (suc t , solveℕ!) (sym p)))

        live : top ≡ 0ₕ∙ (2 + M) → ⊥
        live h = T.rec isProp⊥ (λ { (v , p) → A.fundamental-nonzero
          (sym p ∙ cong (fst P.suspended-restriction) (Initial.other-degree (suc D) (suc M)
            (λ e → <→≢ {n = 2 + D} {m = 2 + M} ((K + t) , solveℕ!) (sym e)) v)
            ∙ pres1 (snd P.suspended-restriction)) }) (P.kernel-connecting-image-suspended class h)

        test : Detected N K B.X → Test.Q.Condition C
        test x = subst (Onto N K) (loops K C)
            (from-thin N K B.X (subst {x = z} (λ j → Thin (0ₕ∙ j {G = ℤ/2} {A = B.X}))
              solveℕ! B.loops) x)
          , subst {x = z} (λ j → (y : coHomRed j ℤ/2 C) → y ≡ 0ₕ∙ j) solveℕ! gap
          , subst {x = 2 + M} (λ j → Σ[ y ∈ coHomRed j ℤ/2 C ] (y ≡ 0ₕ∙ j → ⊥))
            solveℕ! (top , live)

    module Given (detection : T.∥ Detected N K B.X ∥₁) where
      abstract
        blocked : (x : π' (suc m) (S (suc t))) → fst (iterate m (suc t) K) x ≡ ∣ w ∣₂ → ⊥
        blocked = Test.blocked (T.map test detection)

        nonzero : ∣ w ∣₂ ≡ 1π' (suc M) → ⊥
        nonzero p = blocked (1π' (suc m)) (pres1 (snd (iterate m (suc t) K)) ∙ sym p)
