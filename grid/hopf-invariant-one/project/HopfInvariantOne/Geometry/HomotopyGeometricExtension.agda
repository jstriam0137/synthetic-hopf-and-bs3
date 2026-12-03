{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.HomotopyGeometricExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Geometry.GeometricCoefficientAxes as Axis
import HopfInvariantOne.Geometry.BoundedGeometricCoefficientEvaluation as Target
import HopfInvariantOne.Geometry.BoundedGeometricCoefficientAction as Act
import HopfInvariantOne.Geometry.StableCoefficientBasisTest as Word
import HopfInvariantOne.Geometry.BoundedCoefficientWordTransport as Change
import HopfInvariantOne.Geometry.StableReducedOperationUnit as Unit
import HopfInvariantOne.Geometry.ReducedModTwoExponent as Two
import HopfInvariantOne.Geometry.StableOperationGradedProduct as Op
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
open import Cubical.HITs.Pushout.Base using (cofib∙)

module Window (base w : ℕ) (room : w ≤ base) where
  private module T = Stages.Window base w room using (Layer)
  module Row {h : ℕ} {X : Pointed₀} (source : T.Layer h X) (Z : Pointed₀) (k : ℕ) (ample : w ≤ k) where
    module S = Axis.Window.Row base w room source using (module L; module Coordinate; module In; module G; k; ample)
    private
      module L = T.Layer source using (L; a; degree; offset; within; module S)
      source-space = cofib∙ (L.S.projection .fst)
      module C = Target.At source-space S.k w S.ample using (module In; unit)
    module Y = Act.At Z k w ample using (H; module In; module Composite; small)
    private module V = Target.At Z k w ample using (module In; unit)
    Values = (j : Fin (EMCoordinates.count L.L)) → Y.H (L.offset j) .fst
    module By (values : Values) where
      module In (t : ℕ) (b : t ≤ w) where
        private module Q = S.In t b using (module F; module Cell)
        image : (i : Q.F.Labels) → Y.H t .fst
        image i = subst (λ u → Y.H u .fst) (Q.Cell.p i)
          (Y.In.act (Q.Cell.g i) (Q.Cell.f i) (Q.Cell.lo i) (Q.Cell.a i) .fst (values (Q.Cell.j i)))
        open Q.F.To.Named (Y.H t) (Two.doubles (suc (k + t)) Z) image public using (extend; evaluates)
      module Named (j : Fin (EMCoordinates.count L.L)) (e : ℕ) (b : L.offset j + e ≤ w) where
        private
          g = L.offset j
          t = g + e
          x : S.G.H g .fst
          x = S.Coordinate.coordinate j
          module Q = S.In t b using (module F; module Cell)
          module F = In t b using (extend; evaluates)
          src : AbGroupHom (Op.Operations e) (S.G.H t)
          src = C.In.eval g e b x
          lhs rhs : AbGroupHom (Op.Operations e) (Y.H t)
          lhs = compGroupHom src F.extend
          rhs = V.In.eval g e b (values j)
          absolute : EMCoordinates.degree L.L j + e ≡ L.a + t
          absolute = cong (_+ e) (sym (L.degree j)) ∙ sym (+-assoc L.a g e)
          label : BasisWord e → Q.F.Labels
          label θ = j , θ .fst , θ .snd .fst , cong (EMCoordinates.degree L.L j +_) (θ .snd .snd) ∙ absolute
          module Source = Change.Into w S.G.H S.G.In.act
          module Dest = Change.Into w Y.H Y.In.act
          test : (θ : BasisWord e) → lhs .fst (Word.word e θ) ≡ rhs .fst (Word.word e θ)
          test θ = cong (F.extend .fst) (C.In.computes g e b x (Word.word e θ) ∙ sym source-change ∙ Q.Cell.axis i)
            ∙ F.evaluates i ∙ target-change ∙ sym (V.In.computes g e b (values j) (Word.word e θ))
            where
            i = label θ
            source-change = Source.At.compare g (θ .fst) (θ .snd .fst) x e (θ .snd .snd) (Q.Cell.p i) (Q.Cell.lo i) b
            target-change = Dest.At.compare g (θ .fst) (θ .snd .fst) (values j) e (θ .snd .snd) (Q.Cell.p i) (Q.Cell.lo i) b
        abstract
          computes : (a : Op.Operations e .fst) → F.extend .fst (S.G.In.act g e b a .fst x) ≡ Y.In.act g e b a .fst (values j)
          computes a = cong (F.extend .fst) (sym (C.In.computes g e b x a))
            ∙ Word.At.complete e (Y.H t) lhs rhs test a ∙ V.In.computes g e b (values j) a
      private
        natural : {i j : ℕ} (p : i ≡ j) (b : i ≤ w) (c : j ≤ w) (x : S.G.H i .fst) →
          In.extend j c .fst (subst (λ n → S.G.H n .fst) p x) ≡ subst (λ n → Y.H n .fst) p (In.extend i b .fst x)
        natural {i} p = J (λ j p → (b : i ≤ w) (c : j ≤ w) (x : S.G.H i .fst) →
          In.extend j c .fst (subst (λ n → S.G.H n .fst) p x) ≡ subst (λ n → Y.H n .fst) p (In.extend i b .fst x))
          (λ b c x → cong (In.extend i c .fst) (substRefl {B = λ n → S.G.H n .fst} x) ∙ cong (λ d → In.extend i d .fst x) (isProp≤ c b)
            ∙ sym (substRefl {B = λ n → Y.H n .fst} (In.extend i b .fst x))) p
      abstract
        bare : (j : Fin (EMCoordinates.count L.L)) → let g = L.offset j in In.extend g (L.within j) .fst (S.Coordinate.coordinate j) ≡ values j
        bare j = cong (In.extend g (L.within j) .fst) (sym (C.unit g b x))
          ∙ natural p b (L.within j) (S.G.In.act g 0 b Unit.unit .fst x)
          ∙ cong (subst (λ n → Y.H n .fst) p) (Named.computes j 0 b Unit.unit)
          ∙ V.unit g b (values j)
          where
          g : ℕ
          g = L.offset j
          p : g + 0 ≡ g
          p = +-zero g
          b : g + 0 ≤ w
          b = subst (_≤ w) (sym p) (L.within j)
          x : S.G.H g .fst
          x = S.Coordinate.coordinate j
