{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.BarHeadHomotopySquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FreeBarGradedGeneratorTest as Test
import HopfInvariantOne.Geometry.FreeBarPrefixEvaluation as Eval
import HopfInvariantOne.Geometry.BoundedOperationBoundary as Bound

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (more : w ≤ suc k)
  {X₀ X₁ X₂ : Pointed₀} (f : X₂ →∙ X₁) (g : X₁ →∙ X₀) where
  private
    X = PointedArrow.Cofiber f
    Y = PointedArrow.Cofiber g
    module H = Ext.At range s k w ample X using (Values; module In)
    module L = Ext.At range s (suc k) w more Y using (H; Values; module In)
    module P (r : ℕ) = Bar.In range r using (B; free-leading; unit-leading)
    module D (r : ℕ) = Geo.Differential f g ℤ/2 (suc (k + r)) using (differential)
  module From (h : H.Values) (left right : L.Values) where
    private
      module Hi (r : ℕ) (b : r ≤ w) = H.In h r b using (extension; on-unit)
      module Left (r : ℕ) (b : r ≤ w) = L.In left r b using (extension; on-unit)
      module Right (r : ℕ) (b : r ≤ w) = L.In right r b using (extension; on-unit)
      module V (r : ℕ) = AbGroupStr (L.H r .snd) using (_+_)
      lhs rhs : ∀ r → r ≤ w → AbGroupHom (P.free-leading r s) (L.H r)
      lhs r b = compGroupHom (Hi.extension r b) (D.differential r)
      rhs r b = addGroupHom (P.free-leading r s) (L.H r) (Left.extension r b) (Right.extension r b)
      module T = Test.At.Compare range s w L.H lhs rhs using (Units; Prefixes; complete)
      module C = Bound.At.From.Coefficient range s s k w ample more f g h left using (boundary)
    OnGenerators = T.Units
    complete : OnGenerators → (r : ℕ) (b : r ≤ w) (z : P.free-leading r s .fst) →
      D.differential r .fst (Hi.extension r b .fst z) ≡ V._+_ r (Left.extension r b .fst z) (Right.extension r b .fst z)
    complete units = T.complete units prefixes
      where
      on-values : (t : ℕ) (b : t ≤ w) (z : P.B t s .fst) → D.differential t .fst (h t b .fst z) ≡ V._+_ t (left t b .fst z) (right t b .fst z)
      on-values t b z = sym (cong (D.differential t .fst) (Hi.on-unit t b z)) ∙ units t b z ∙ cong₂ (V._+_ t) (Left.on-unit t b z) (Right.on-unit t b z)
      prefixes : T.Prefixes
      prefixes a θ t ok z = cong (D.differential r .fst) (Hθ.computes t ok z)
        ∙ C.boundary a θ t ok (h t O.tail-fits .fst z)
        ∙ cong (O.operate .fst) (on-values t O.tail-fits z)
        ∙ IsGroupHom.pres· (O.operate .snd) (left t O.tail-fits .fst z) (right t O.tail-fits .fst z)
        ∙ cong₂ (V._+_ r) (sym (Lθ.computes t ok z)) (sym (Rθ.computes t ok z))
        where
        r = suc a + t
        module Hθ = Eval.At.In range s k w ample X h a θ using (computes)
        module Lθ = Eval.At.In range s (suc k) w more Y left a θ using (computes; module InDegree)
        module Rθ = Eval.At.In range s (suc k) w more Y right a θ using (computes)
        module O = Lθ.InDegree t ok using (tail-fits; operate)
