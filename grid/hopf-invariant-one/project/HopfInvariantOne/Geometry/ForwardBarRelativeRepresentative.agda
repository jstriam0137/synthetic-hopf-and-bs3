{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardBarRelativeRepresentative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Milnor
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.FiniteFullDualSecondPage as Dual
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Rel
import HopfInvariantOne.Geometry.CoordinateComplexComparison as Coord
import HopfInvariantOne.Geometry.ForwardBarTripleReader as Reader
import HopfInvariantOne.Geometry.ForwardMilnorHomologyReader as Final
import HopfInvariantOne.Comparison.Homology as H
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)

module At {X : Pointed₀} {A B C : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (j : Observations (Stage.next g) C)
  (range : Milnor.Cutoffs) (s k w : ℕ) (a₀ : w ≤ 4 + k) (a₁ : w ≤ 3 + k) (a₂ : w ≤ 2 + k)
  (t : ℕ) (ok : t ≤ w) where
  private
    n = k + t
    module F = Full.Layer f (2 + n) using (Q; Coverage; module F)
    module G = Full.Layer g (suc n) using (Q; Coverage; module F)
    module J = Full.Layer j n using (Q; Coverage; module F)
    module R = Rel.At f g j n using (source; target; equivalence)
    module A₀ = Ext.At range s (4 + k) w a₀ F.Q using (Values)
    module A₁ = Ext.At range (suc s) (3 + k) w a₁ G.Q using (Values)
    module A₂ = Ext.At range (2 + s) (2 + k) w a₂ J.Q using (Values)
    module D = H.Construction R.source using (Cycles; class)
    module N = Cobar.In.Cohomology range t s using (target; homology-equivalence)
    module Z = H.Construction N.target using (Cycles; class)
  module From (a : F.Coverage) (b : G.Coverage) (c : J.Coverage)
    (u : A₀.Values) (v : A₁.Values) (z : A₂.Values) where
    private
      module T = Reader.At.From f g j range s k w a₀ a₁ a₂ t ok a b c u v z using (First; Second; module Laws)
      module I = Dual.Pair.In f g (suc n) a b using (module I; module O; differential; chain-square)
      module O = Dual.Pair.In g j n b c using (module O; differential; chain-square)
      module P = Coord.Conjugate R.target F.F.G G.F.G J.F.G I.I.chart I.O.chart O.O.chart
        I.differential O.differential I.chain-square O.chain-square using (target; homology-equivalence; comparison)
    module With (p : T.First) (q : T.Second) where
      private
        module L = T.Laws p q using (read; read-computes; chain)
        module V = Final.At.From range t s R.source P.target (compGroupEquiv R.equivalence P.homology-equivalence) L.chain using (read-computes)
      -- Only the outgoing vanishing proof differs between these two presentations.
      representative : D.Cycles .fst → Z.Cycles .fst
      representative x = H.Induced.onCycles L.chain (H.Induced.onCycles P.comparison (x .fst , x .snd))
      on-middle : (x : D.Cycles .fst) → representative x .fst ≡ H.ChainMap.onMiddle L.chain .fst (I.O.chart .fst .fst (x .fst))
      on-middle x = refl
      abstract
        on-class : (x : D.Cycles .fst) → L.read .fst (D.class x)
          ≡ GroupEquiv→GroupHom (invGroupEquiv N.homology-equivalence) .fst (Z.class (representative x))
        on-class x = cong (λ h → h .fst (D.class x)) (L.read-computes ∙ V.read-computes)
          ∙ cong (λ y → GroupEquiv→GroupHom (invGroupEquiv N.homology-equivalence) .fst (Z.class y))
              (H.Construction.cycle≡ N.target refl)
