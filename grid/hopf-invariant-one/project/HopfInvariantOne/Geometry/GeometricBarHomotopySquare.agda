{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.GeometricBarHomotopySquare where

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
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FreeBarOperationGeneratorTest as Test
import HopfInvariantOne.Geometry.FreeBarPrefixEvaluation as Eval
import HopfInvariantOne.Geometry.FreeBarPositiveOperationChain as Chain
import HopfInvariantOne.Geometry.FreeBarWordExtensionLinearity as Linear
import HopfInvariantOne.Geometry.GeometricDifferentialAfterBarExtension as Upper
import HopfInvariantOne.Geometry.BarExtensionAfterDifferential as Lower

module At (range : G.Cutoffs) (s k w : ℕ) (ample : w ≤ k) (more : w ≤ suc k)
  {X₀ X₁ X₂ : Pointed₀} (f : X₂ →∙ X₁) (g : X₁ →∙ X₀) where
  private
    X = PointedArrow.Cofiber f
    Y = PointedArrow.Cofiber g
    module P (r : ℕ) = Bar.In range r using (free-leading; unit-leading; differential)
    module D (r : ℕ) = Geo.Differential f g ℤ/2 (suc (k + r)) using (differential)
    module A = Ext.At range (suc s) k w ample X using (Values; module In)
    module B = Ext.At range (suc s) (suc k) w more Y using (H; Values; module In)
    module C = Ext.At range s (suc k) w more Y using (Values; module In)
  module From (h : A.Values) (previous : C.Values) (left right : B.Values) where
    private
      module Hi (r : ℕ) (b : r ≤ w) = A.In h r b using (extension)
      module Pr (r : ℕ) (b : r ≤ w) = C.In previous r b using (extension)
      module L (r : ℕ) (b : r ≤ w) = B.In left r b using (extension)
      module R (r : ℕ) (b : r ≤ w) = B.In right r b using (extension)
      lhs rhs : ∀ r → r ≤ w → AbGroupHom (P.free-leading r (suc s)) (B.H r)
      lhs r b = addGroupHom (P.free-leading r (suc s)) (B.H r) (compGroupHom (Hi.extension r b) (D.differential r))
        (compGroupHom (P.differential r s) (Pr.extension r b))
      rhs r b = addGroupHom (P.free-leading r (suc s)) (B.H r) (L.extension r b) (R.extension r b)
      module T = Test.At.From range (suc s) w B.H lhs rhs using (Units; Action; module To)
      module O (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) (ok : suc a + t ≤ w) = Eval.At.In.InDegree range s (suc k) w more Y previous a θ t ok using (tail-fits; operate)
      operate : T.Action
      operate a θ t ok = O.operate a θ t ok .fst
      module Testing = T.To operate using (IsLinear; complete)
      module AtOperation (a : ℕ) (θ : BasisWord (suc a)) (t : ℕ) (ok : suc a + t ≤ w) where
        r = suc a + t
        b = O.tail-fits a θ t ok
        op = O.operate a θ t ok
        module Tgt = AbGroupStr (B.H r .snd)
        module Act = Chain.At range a θ t using (action; chain)
        module V (x : P.free-leading t (suc s) .fst) where
          y = P.differential t s .fst x
          dx = D.differential t .fst (Hi.extension t b .fst x)
          px = Pr.extension t b .fst y
          lx = L.extension t b .fst x
          rx = R.extension t b .fst x
          left-equivariant : lhs r ok .fst (Act.action (suc s) .fst x) ≡ op .fst (lhs t b .fst x)
          left-equivariant = cong₂ Tgt._+_ (Upper.At.From.equivariant range s k w ample more f g h previous a θ t ok x)
            (Lower.At.equivariant range s (suc k) w more Y previous a θ t ok x)
            ∙ sym (IsGroupHom.pres· (op .snd) dx px)
          right-equivariant : rhs r ok .fst (Act.action (suc s) .fst x) ≡ op .fst (rhs t b .fst x)
          right-equivariant = cong₂ Tgt._+_ (Linear.At.By.linear range (suc s) (suc k) w more Y left a θ t ok x)
              (Linear.At.By.linear range (suc s) (suc k) w more Y right a θ t ok x)
            ∙ sym (IsGroupHom.pres· (op .snd) lx rx)
    OnGenerators = T.Units
    complete : OnGenerators → (r : ℕ) (b : r ≤ w) (z : P.free-leading r (suc s) .fst) → lhs r b .fst z ≡ rhs r b .fst z
    complete units = Testing.complete units AtOperation.V.left-equivariant AtOperation.V.right-equivariant
