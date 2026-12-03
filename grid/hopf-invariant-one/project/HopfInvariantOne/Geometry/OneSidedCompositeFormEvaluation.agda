{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.OneSidedCompositeFormEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Algebra.FreeLeadingFormCoefficientChange as Bit
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Gr
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as U
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as B
import HopfInvariantOne.Geometry.GeometricBarFormPullback as PullU
import HopfInvariantOne.Geometry.BarGeometricFormPullback as PullB

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row (h : ℕ) {X : Pointed₀} (layer : T.Layer (suc h) X) (range : Gr.Cutoffs) (s : ℕ) (ample : w ≤ (2 + h) + base) where
    private
      module L = T.Layer layer using (obs)
      k = (2 + h) + base
      module F (t : ℕ) = Full.Layer L.obs ((h + base) + t) using (Q; module F)
      Z = F.Q 0
      module Fwd = B.At range s k w ample Z using (Values; module In)
      module Rev = U.Window.Row base w room layer range s using (Values; module By)
    module From (b : Fwd.Values) (u : Rev.Values) (t : ℕ) (i : t ≤ w) where
      private
        module R = Bar.In range t using (B)
        module E = Bit.At (R.B s) (R.B (suc s)) using (numeric; module Post)
        module V = Forms.At (R.B s) (R.B (suc s)) Scalars using (Forms)
        module P = PullB.At.From range s k w ample Z b t i using (pull; on-word)
        module M = PullU.Window.Row.By.In base w room layer range s u t i ((h + base) + t) refl using (full; on-class)
        num : AbGroupHom Scalars ℤ/2
        num = GroupEquiv→GroupHom (invGroupEquiv binary)
        H : AbGroup ℓ-zero
        H = coHomRedGr (suc (k + t)) ℤ/2 Z
      forward : AbGroupHom (F.F.G t) V.Forms
      forward = compGroupHom P.pull (GroupEquiv→GroupHom E.numeric)
      reverse : AbGroupHom V.Forms (F.F.G t)
      reverse = compGroupHom (E.Post.post num) M.full
      raw : AbGroupHom H H
      raw = compGroupHom (Rev.By.extend u t i) (Fwd.In.extension b t i)
      abstract
        computes : (α : F.F.G t .fst) (x : H .fst) →
          reverse .fst (forward .fst α) .fst .fst x ≡ α .fst .fst (raw .fst x)
        computes α x = M.on-class (E.Post.post num .fst (forward .fst α)) x
          ∙ retEq (binary .fst) _ ∙ P.on-word α _
          ∙ cong (λ z → α .fst .fst (raw .fst z)) (substRefl {B = λ d → coHomRed d ℤ/2 Z} x)
