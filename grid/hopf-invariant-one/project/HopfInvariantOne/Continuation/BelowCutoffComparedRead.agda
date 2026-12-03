{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.BelowCutoffComparedRead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.CofiberQuotientNaturality as Cof
import HopfInvariantOne.Geometry.BarWordExtensionRestriction as Cut
import HopfInvariantOne.Geometry.ForwardBarWordPullback as Pull
import HopfInvariantOne.Geometry.ForwardBarTripleReader as Read
import HopfInvariantOne.Geometry.RestrictedHomotopicTripleReaders as Homotopy
import HopfInvariantOne.Geometry.ForwardBarHomotopyTranspose as Transpose
import HopfInvariantOne.Continuation.BelowCutoffPulledRead as Geo
import HopfInvariantOne.Continuation.BelowCutoffRelativeTriple as Triple
import HopfInvariantOne.Comparison.Homology as H

-- The same restricted homotopy computes the comparison on any three
-- successive rows. Both ends are the original, unrestricted readers.
module At {X Y : Pointed₀} {A B C A′ B′ C′ : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (j : Observations (Stage.next g) C)
  (f′ : Observations Y A′) (g′ : Observations (Stage.next f′) B′) (j′ : Observations (Stage.next g′) C′)
  (u : X →∙ Y) (v : Stage.next f →∙ Stage.next f′)
  (x : Stage.next g →∙ Stage.next g′) (y : Stage.next j →∙ Stage.next j′)
  (p : u ∘∙ Stage.projection f ≡ Stage.projection f′ ∘∙ v)
  (q : v ∘∙ Stage.projection g ≡ Stage.projection g′ ∘∙ x)
  (e : x ∘∙ Stage.projection j ≡ Stage.projection j′ ∘∙ y)
  (range : G.Cutoffs) (s k small wide : ℕ) (fits : small ≤ wide)
  (l₀ : wide ≤ 4 + k) (l₁ : wide ≤ 3 + k) (l₂ : wide ≤ 2 + k)
  (h₀ : small ≤ 4 + k) (h₁ : small ≤ 3 + k) (h₂ : small ≤ 2 + k)
  (t : ℕ) (ok : t ≤ small) where
  private
    n = k + t
    cap₀ = ≤-trans fits l₀
    cap₁ = ≤-trans fits l₁
    cap₂ = ≤-trans fits l₂
    big = ≤-trans ok fits
    module F = Full.Layer f (2 + n) using (Coverage; Q)
    module M = Full.Layer g (suc n) using (Coverage; Q)
    module J′ = Full.Layer j n using (Coverage; Q)
    module A₀ = Full.Layer f′ (2 + n) using (Coverage; Q)
    module A₁ = Full.Layer g′ (suc n) using (Coverage; Q)
    module A₂ = Full.Layer j′ n using (Coverage; Q)
    v₀ = Cof.Construction.map (Stage.projection f) (Stage.projection f′) v u p
    v₁ = Cof.Construction.map (Stage.projection g) (Stage.projection g′) x v q
    v₂ = Cof.Construction.map (Stage.projection j) (Stage.projection j′) y x e
    α = Triple.At.map f g j f′ g′ j′ u v x y p q e n
  module From (a : F.Coverage) (b : M.Coverage) (c : J′.Coverage)
    (a′ : A₀.Coverage) (b′ : A₁.Coverage) (c′ : A₂.Coverage)
    (z₀ : Ext.At.Values range s (4 + k) wide l₀ F.Q)
    (z₁ : Ext.At.Values range (suc s) (3 + k) wide l₁ M.Q)
    (z₂ : Ext.At.Values range (2 + s) (2 + k) wide l₂ J′.Q)
    (w₀ : Ext.At.Values range s (4 + k) small h₀ A₀.Q)
    (w₁ : Ext.At.Values range (suc s) (3 + k) small h₁ A₁.Q)
    (w₂ : Ext.At.Values range (2 + s) (2 + k) small h₂ A₂.Q) where
    private
      cut₀ = Cut.At.restrict range s (4 + k) small wide fits cap₀ l₀ F.Q z₀
      cut₁ = Cut.At.restrict range (suc s) (3 + k) small wide fits cap₁ l₁ M.Q z₁
      cut₂ = Cut.At.restrict range (2 + s) (2 + k) small wide fits cap₂ l₂ J′.Q z₂
      pull₀ = Pull.At.From.values range s (4 + k) small cap₀ v₀ w₀
      pull₁ = Pull.At.From.values range (suc s) (3 + k) small cap₁ v₁ w₁
      pull₂ = Pull.At.From.values range (2 + s) (2 + k) small cap₂ v₂ w₂
      module R = Read.At.From f g j range s k wide l₀ l₁ l₂ t big a b c z₀ z₁ z₂ using (First; Second; module Laws)
      module S = Read.At.From f g j range s k small cap₀ cap₁ cap₂ t ok a b c cut₀ cut₁ cut₂ using (First; Second; module Laws)
      module P = Read.At.From f g j range s k small cap₀ cap₁ cap₂ t ok a b c pull₀ pull₁ pull₂ using (First; Second; module Laws)
      module T = Read.At.From f′ g′ j′ range s k small h₀ h₁ h₂ t ok a′ b′ c′ w₀ w₁ w₂ using (First; Second; module Laws)
      module N = Homotopy.At.From.Under f g j range s k small wide fits l₀ l₁ l₂ t ok a b c z₀ z₁ z₂ pull₀ pull₁ pull₂ using (module Maps)
      module Fwd = Geo.At.From f g j f′ g′ j′ u v x y p q e range s k small cap₀ cap₁ cap₂ t ok a b c a′ b′ c′ w₀ w₁ w₂ using (module Bounds)
    module Under (si : S.First) (so : S.Second) (ri : R.First) (ro : R.Second)
      (pi : P.First) (po : P.Second) (ti : T.First) (to : T.Second)
      (prior : Ext.At.Values range s (3 + k) small cap₁ M.Q)
      (next : Ext.At.Values range (suc s) (2 + k) small cap₂ J′.Q) where
      private
        module N′ = N.Maps.With si so ri ro pi po prior next using (agrees)
        module Law = Transpose.At.From g j range s k small cap₁ cap₂ t ok b c prior next cut₁ pull₁ using (Law)
      abstract
        natural : Law.Law → R.Laws.read ri ro ≡ compGroupHom (H.Induced.onHomologyHom α) (T.Laws.read ti to)
        natural agreement = N′.agrees agreement ∙ Fwd.Bounds.natural pi po h₀ h₁ h₂ ti to
