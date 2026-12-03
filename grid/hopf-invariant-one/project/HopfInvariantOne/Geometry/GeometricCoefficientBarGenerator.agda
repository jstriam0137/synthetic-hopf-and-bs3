{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricCoefficientBarGenerator where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; isSetℕ)
open import Cubical.Data.Nat.Order using (_<_; _≤_; isProp≤; suc-≤-suc; ≤-trans; ≤SumRight; ≤SumLeft; ≤-sucℕ)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteFreeLayerBarExtension as Ext
import HopfInvariantOne.Geometry.GeometricBarNamedCoefficient as Named
import HopfInvariantOne.Geometry.GeometricCoefficientAxes as Axes
import HopfInvariantOne.Geometry.GeometricLayerWordCoordinates as Raw
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Gr
import HopfInvariantOne.Geometry.StableReducedOperationAction as Act
import HopfInvariantOne.Geometry.FreeBarGradedCoefficientAction as Bar
import HopfInvariantOne.Geometry.StableMilnorChangeOfBasis as O

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (layer : T.Layer h X) (range : Gr.Cutoffs) (s : ℕ) where
    private
      module E = Ext.Window.Row base w room layer range s using (Values; module By)
      module A = Axes.Window.Row base w room layer using (k; module L; module Coordinate; module G)
      module L = A.L using (L; a; k; degree; offset; obs; weak; minimum; simple)
      module R = Raw.At L.obs (suc L.k) (suc L.k) (suc L.k) L.weak L.minimum L.minimum L.simple L.minimum using (layer)
      H : ℕ → Type₀
      H n = coHomRed n ℤ/2 R.layer
    module At (values : E.Values) (j : Fin (EMCoordinates.count L.L)) (e : ℕ) (b : L.offset j + e ≤ w) where
      private
        g = L.offset j
        module F = E.By values (g + e) b using (extend)
        module C = Named.Window.Row.At base w room layer range s j e b values using (evaluates)
        module B = Bar.At.In range s g e using (eval)
        x : H (L.a + g)
        x = A.Coordinate.coordinate j
        p q : (L.a + g) + e ≡ L.a + (g + e)
        p = cong suc (sym (+-assoc A.k g e))
        q = sym (+-assoc L.a g e)
        original : e < L.a + g
        original = suc-≤-suc (≤-trans (≤SumRight {n = e} {k = g}) (≤-trans b (≤-trans room
          (≤-trans (≤SumRight {n = base} {k = h}) (≤-trans (≤SumLeft {n = L.k} {k = g}) ≤-sucℕ)))))
        adjust : (a : O.At.Free e .fst) (l r : e < (L.a + g)) →
          subst H p (Act.At.On.action (A.k + g) e l a R.layer .fst x) ≡
          subst H q (Act.At.On.action (A.k + g) e r a R.layer .fst x)
        adjust a l r = cong₂ (λ path bound → subst H path (Act.At.On.action (A.k + g) e bound a R.layer .fst x))
          (isSetℕ _ _ p q) (isProp≤ l r)
      abstract
        evaluates : (a : O.At.Free e .fst) → F.extend .fst (A.G.In.act g e b a .fst x) ≡ B.eval (values j) .fst a
        evaluates a = cong (F.extend .fst) (adjust a (A.G.small g e b) original) ∙ C.evaluates a
