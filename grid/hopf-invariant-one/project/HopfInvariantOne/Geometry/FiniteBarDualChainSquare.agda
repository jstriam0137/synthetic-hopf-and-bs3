{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteBarDualChainSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; GroupHom≡)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Algebra.FreeLeadingBarForms as Forms
import HopfInvariantOne.Algebra.FreeLeadingFormCoefficientChange as Numeric
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.BarGeometricFormPullback as Pull
import HopfInvariantOne.Geometry.FiniteFullDualSecondPage as Dual
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.IntrinsicAdamsSecondPage as Old

module At {X : Pointed₀} {L M : EMCoordinates} (f : Observations X L) (g : Observations (Stage.next f) M)
  (range : G.Cutoffs) (s k w : ℕ) (large₀ : w ≤ 3 + k) (large₁ : w ≤ 2 + k) (t : ℕ) (ok : t ≤ w) where
  private
    n = k + t
    module A = Full.Layer f (suc n) using (Q; Coverage; module F)
    module B = Full.Layer g n using (Q; Coverage; module F)
    module Dom = Ext.At range s (3 + k) w large₀ A.Q using (Values; module In)
    module Cod = Ext.At range (suc s) (2 + k) w large₁ B.Q using (Values; module In)
    module R = Bar.In range t using (B; differential; free-leading)
    module U = Forms.At (R.B s) (R.B (suc s)) Scalars using (Forms)
    module V = Forms.At (R.B (suc s)) (R.B (suc (suc s))) Scalars using (Forms; form-equal)
    module Δ = Cobar.In.Step range t s using (differential)
    module H = Old.Pair.F.D.H f g n using (differential)
  module From (c : A.Coverage) (d : B.Coverage) (a : Dom.Values) (b : Cod.Values) where
    private
      module P = Dual.Pair.In f g n c d using (differential; on-class)
      module F₀ = Pull.At.From range s (3 + k) w large₀ A.Q a t ok using (pull)
      module F₁ = Pull.At.From range (suc s) (2 + k) w large₁ B.Q b t ok using (pull)
      module E = Dom.In a t ok using (extension)
      module F = Cod.In b t ok using (extension)
    low : AbGroupHom A.F.G U.Forms
    low = compGroupHom F₀.pull (GroupEquiv→GroupHom (Numeric.At.numeric (R.B s) (R.B (suc s))))
    high : AbGroupHom B.F.G V.Forms
    high = compGroupHom F₁.pull (GroupEquiv→GroupHom (Numeric.At.numeric (R.B (suc s)) (R.B (suc (suc s)))))
    -- This premise is exactly the row square of the augmented comparison.
    -- No further compatibility of any termwise reader is required.
    commutes : ((z : R.free-leading (suc s) .fst) → H.differential (3 + n) .fst (F.extension .fst z) ≡ E.extension .fst (R.differential s .fst z)) →
      (x : A.F.G .fst) → high .fst (P.differential .fst x) ≡ Δ.differential .fst (low .fst x)
    commutes chain x = V.form-equal (GroupHom≡ (funExt λ z → cong (binary .fst .fst)
      (P.on-class x (F.extension .fst z) ∙ cong (x .fst .fst) (chain z))))
