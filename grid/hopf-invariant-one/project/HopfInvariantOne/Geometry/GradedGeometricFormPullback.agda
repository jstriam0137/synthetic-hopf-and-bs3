{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GradedGeometricFormPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_≤_; ¬-<-zero)
open import Cubical.Data.List.Base using ([]; _∷_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom; invGroupEquiv)
import HopfInvariantOne.Algebra.BoundedRowRegrading as Change
import HopfInvariantOne.Algebra.AdmissibleWords as Words
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.GeometricCoefficientAxes as Axes
import HopfInvariantOne.Geometry.BoundedGeometricCoefficientAction as Act
import HopfInvariantOne.Geometry.FinitePositiveWordDual as Finite
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.BoundedPositiveFormVanishing as Kill
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row (h : ℕ) {X : Pointed₀} (layer : T.Layer (suc h) X) (Z : Pointed₀) (k : ℕ) (ample : w ≤ k) where
    private
      module S = Axes.Window.Row base w room layer using (module L; module G; module In; module Coordinate)
      module D = Act.At Z k w ample using (H; module In)
    module By (m : (t : ℕ) → t ≤ w → AbGroupHom (S.G.H t) (D.H t))
      (linear : (g e : ℕ) (l : g ≤ w) (b : g + e ≤ w) (a : Op.Operations e .fst) (x : S.G.H g .fst) →
        m (g + e) b .fst (S.G.In.act g e b a .fst x) ≡ D.In.act g e b a .fst (m g l .fst x))
      (t : ℕ) (b : t ≤ w) where
      private
        n = (h + base) + t
        module C = S.In t b using (module Cell; module F)
        module F = Finite.Window.Row.In base w room layer n t b refl using (forms; Index; tests; chart)
        module R = Full.Layer S.L.obs n using (module F)
        module V = Full.Forms Z (suc (k + t)) using (G)
        module With (α : V.G .fst) where
          raw = compGroupHom (m t b) (α .fst)
          axis : (i : F.Index) → F.tests .fst raw i ≡ AbGroupStr.0g (ℤ/2 .snd)
          axis ((j , [] , _ , eq) , ne) = Empty.rec (ne (sym (+-zero _) ∙ eq))
          axis ((j , (zero ∷ v) , adm , _) , _) = Empty.rec (¬-<-zero (adm .fst))
          axis ((j , (suc a ∷ v) , adm , eq) , _) =
            cong (α .fst .fst) (cong (m t b .fst) (sym A.axis)
            ∙ Change.At.natural S.G.H D.H w m A.p A.lo b z
            ∙ cong (subst (λ u → D.H u .fst) A.p) (linear A.g A.f (S.L.within j) A.lo A.a x))
            ∙ Kill.At.In.vanishes Z k w ample A.g (a + Words.degree v) t A.lo A.p A.a α (m A.g (S.L.within j) .fst x)
            where
            module A = C.Cell (j , (suc a ∷ v) , adm , eq) using (axis; g; f; a; lo; p)
            x : S.G.H A.g .fst
            x = S.Coordinate.coordinate j
            z : S.G.H (A.g + A.f) .fst
            z = S.G.In.act A.g A.f A.lo A.a .fst x
        finite : AbGroupHom V.G F.forms
        finite .fst α = With.raw α , funExt (With.axis α)
        finite .snd = makeIsGroupHom (λ _ _ → kerGroup≡ F.tests (GroupHom≡ refl))
      abstract
        pull : AbGroupHom V.G R.F.G
        pull = compGroupHom finite (GroupEquiv→GroupHom (invGroupEquiv F.chart))
        on-class : (α : V.G .fst) (x : S.G.H t .fst) → pull .fst α .fst .fst x ≡ α .fst .fst (m t b .fst x)
        on-class α x = cong (λ v → v .fst .fst x) (secEq (F.chart .fst) (finite .fst α))
