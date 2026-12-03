{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricCoefficientAxes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤SumRight; ≤-sucℕ)
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Algebra.AdmissibleWords as W
import HopfInvariantOne.Algebra.AdemRewriting as A
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteFreeLayerGeneratorExtension as Free
import HopfInvariantOne.Geometry.FreeLayerNamedCoordinate as Named
import HopfInvariantOne.Geometry.FiniteGradedFreeLayer as Shift
import HopfInvariantOne.Geometry.ShiftedFreeLayerWordAction as Word
import HopfInvariantOne.Geometry.GeometricLayerWordCoordinates as Raw
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as O
import HopfInvariantOne.Geometry.StableReducedOperationAction as Op
import HopfInvariantOne.Geometry.BoundedGeometricCoefficientAction as Act

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) where
    module L = T.Layer layer using (a; k; L; degree; offset; within; obs; weak; minimum; simple)
    private module R = Raw.At L.obs (suc L.k) (suc L.k) (suc L.k) L.weak L.minimum L.minimum L.simple L.minimum using (layer; module G)
    k : ℕ
    k = suc L.k
    ample : w ≤ k
    ample = ≤-trans room (≤-trans (≤SumRight {n = base} {k = h}) ≤-sucℕ)
    module G = Act.At R.layer k w ample using (H; module In; module Composite; small)
    module Coordinate (j : Fin (EMCoordinates.count L.L)) = Named.Window.Row.At base w room layer j using (coordinate)
    module In (t : ℕ) (ok : t ≤ w) where
      module F = Free.Window.Row base w room layer t ok using (H; Labels; actual; module To)
      module Cell (i : F.Labels) where
        j : Fin (EMCoordinates.count L.L)
        j = i .fst
        g f : ℕ
        g = L.offset j
        f = W.degree (i .snd .fst)
        p : g + f ≡ t
        p = Shift.Shift.lower L.a g (EMCoordinates.degree L.L j) t (L.degree j) (i .snd) .snd .snd
        lo : g + f ≤ w
        lo = subst (_≤ w) (sym p) ok
        θ : A.BasisWord f
        θ = i .snd .fst , i .snd .snd .fst , refl
        a : O.At.Free f .fst
        a = O.At.Sum.basis f θ .fst true
        private
          H : ℕ → Type₀
          H d = coHomRed d ℤ/2 R.layer
          shift = sym (+-assoc k g f)
          q : suc (k + g) + f ≡ L.a + t
          q = cong suc shift ∙ cong (L.a +_) p
          x : H (L.a + g)
          x = Coordinate.coordinate j
          z : H (suc ((k + g) + f))
          z = Op.At.On.action (k + g) f (G.small g f lo) a R.layer .fst x
        abstract
          axis : subst (λ u → G.H u .fst) p (G.In.act g f lo a .fst x) ≡ F.actual i
          axis = sym (substComposite H (cong suc shift) (cong (L.a +_) p) z)
            ∙ Word.At.evaluate R.layer (k + g) f (G.small g f lo) (L.a + t) q θ (EMCoordinates.degree L.L j)
                (L.degree j) (R.G.P.projection j) (i .snd .snd .snd)
