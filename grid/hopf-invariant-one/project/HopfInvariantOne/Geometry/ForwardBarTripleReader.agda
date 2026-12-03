{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardBarTripleReader where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.ActualFreeBarHomCobar as Cobar
import HopfInvariantOne.Geometry.FiniteFullDualSecondPage as Dual
import HopfInvariantOne.Geometry.FiniteBarDualChainSquare as Square
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Actual
import HopfInvariantOne.Geometry.CoordinateComplexComparison as Change
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Geo
import HopfInvariantOne.Geometry.ForwardMilnorHomologyReader as Reader
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Comparison.Homology as H

module At {X : Pointed₀} {A B C : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (j : Observations (Stage.next g) C)
  (range : G.Cutoffs) (s k w : ℕ) (large₀ : w ≤ 4 + k) (large₁ : w ≤ 3 + k) (large₂ : w ≤ 2 + k)
  (t : ℕ) (ok : t ≤ w) where
  private
    n = k + t
    module U = Full.Layer f (2 + n) using (Q; Coverage; module F)
    module M = Full.Layer g (suc n) using (Q; Coverage; module F)
    module L = Full.Layer j n using (Q; Coverage; module F)
    module A₀ = Ext.At range s (4 + k) w large₀ U.Q using (Values; module In)
    module A₁ = Ext.At range (suc s) (3 + k) w large₁ M.Q using (Values; module In)
    module A₂ = Ext.At range (2 + s) (2 + k) w large₂ L.Q using (Values; module In)
    module R = Actual.At f g j n using (source; target; equivalence)
    module F = Bar.In range t using (free-leading; differential)
    module N = Cobar.In.Cohomology range t s using (target)
    module D = Geo.Differential (Stage.projection g) (Stage.projection f) ℤ/2 (4 + n) using (differential)
    module E = Geo.Differential (Stage.projection j) (Stage.projection g) ℤ/2 (3 + n) using (differential)

  module From (a : U.Coverage) (b : M.Coverage) (c : L.Coverage) (u : A₀.Values) (v : A₁.Values) (z : A₂.Values) where
    private
      module I = Dual.Pair.In f g (suc n) a b using (module I; module O; differential; chain-square)
      module O = Dual.Pair.In g j n b c using (module O; differential; chain-square)
      module P = Change.Conjugate R.target U.F.G M.F.G L.F.G I.I.chart I.O.chart O.O.chart
        I.differential O.differential I.chain-square O.chain-square using (target; homology-equivalence)
      module S = Square.At.From f g range s (suc k) w large₀ large₁ t ok a b u v using (low; high; commutes)
      module T = Square.At.From g j range (suc s) k w large₁ large₂ t ok b c v z using (high; commutes)
    First = (x : F.free-leading (suc s) .fst) →
      D.differential .fst (A₁.In.extension v t ok .fst x) ≡ A₀.In.extension u t ok .fst (F.differential s .fst x)
    Second = (x : F.free-leading (2 + s) .fst) →
      E.differential .fst (A₂.In.extension z t ok .fst x) ≡ A₁.In.extension v t ok .fst (F.differential (suc s) .fst x)
    module Laws (p : First) (q : Second) where
      chain : H.ChainMap P.target N.target
      H.ChainMap.onIncoming chain = S.low
      H.ChainMap.onMiddle chain = S.high
      H.ChainMap.onOutgoing chain = T.high
      H.ChainMap.incoming-square chain = S.commutes p
      H.ChainMap.outgoing-square chain = T.commutes q
      abstract
        read : AbGroupHom (H.Construction.Homology R.source) (BG.CohomologyPositive t s)
        read = Reader.At.From.read range t s R.source P.target
          (compGroupEquiv R.equivalence P.homology-equivalence) chain
        read-computes : read ≡ Reader.At.From.read range t s R.source P.target
          (compGroupEquiv R.equivalence P.homology-equivalence) chain
        read-computes = refl
