{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ForwardBarTripleReaderHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.BoundedFreeBarWordExtension as Ext
import HopfInvariantOne.Geometry.FullRelativeLayerEvaluation as Full
import HopfInvariantOne.Geometry.FiniteFullDualSecondPage as Dual
import HopfInvariantOne.Geometry.RelativeComplexPresentation as Actual
import HopfInvariantOne.Geometry.CoordinateComplexComparison as Change
import HopfInvariantOne.Geometry.ForwardBarTripleReader as R
import HopfInvariantOne.Geometry.ForwardBarHomotopyTranspose as T
import HopfInvariantOne.Geometry.ParallelForwardMilnorReaders as Parallel

module At {X : Pointed₀} {A B C : EMCoordinates}
  (f : Observations X A) (g : Observations (Stage.next f) B) (j : Observations (Stage.next g) C)
  (range : G.Cutoffs) (s k w : ℕ) (b₀ : w ≤ 4 + k) (b₁ : w ≤ 3 + k) (b₂ : w ≤ 2 + k) (t : ℕ) (ok : t ≤ w) where
  private
    n = k + t
    module U = Full.Layer f (2 + n) using (Q; Coverage; module F)
    module M = Full.Layer g (suc n) using (Q; Coverage; module F)
    module O = Full.Layer j n using (Q; Coverage; module F)
    module A₀ = Ext.At range s (4 + k) w b₀ U.Q using (Values)
    module A₁ = Ext.At range (suc s) (3 + k) w b₁ M.Q using (Values)
    module A₂ = Ext.At range (2 + s) (2 + k) w b₂ O.Q using (Values)
    module P = Ext.At range s (3 + k) w b₁ M.Q using (Values)
    module N = Ext.At range (suc s) (2 + k) w b₂ O.Q using (Values)
    module R₀ = Actual.At f g j n using (source; target; equivalence)
  module Covered (a : U.Coverage) (b : M.Coverage) (c : O.Coverage) where
    private
      module I = Dual.Pair.In f g (suc n) a b using (module I; module O; differential; chain-square)
      module J = Dual.Pair.In g j n b c using (module O; differential; chain-square)
      module Z = Change.Conjugate R₀.target U.F.G M.F.G O.F.G I.I.chart I.O.chart J.O.chart I.differential J.differential I.chain-square J.chain-square using (target; homology-equivalence)
      module V (u : A₀.Values) (v : A₁.Values) (z : A₂.Values) = R.At.From f g j range s k w b₀ b₁ b₂ t ok a b c u v z using (First; Second; module Laws)
      module Eq = Parallel.At range t s R₀.source Z.target (compGroupEquiv R₀.equivalence Z.homology-equivalence) using (module From)
    module Between (u u' : A₀.Values) (v v' : A₁.Values) (z z' : A₂.Values)
      (p : V.First u v z) (q : V.Second u v z) (p' : V.First u' v' z') (q' : V.Second u' v' z') where
      private
        module F = V.Laws u v z p q using (read; read-computes; chain)
        module G₁ = V.Laws u' v' z' p' q' using (read; read-computes; chain)
      module With (prior : P.Values) (next : N.Values) where
        private module H = T.At.From g j range s k w b₁ b₂ t ok b c prior next v v' using (Law; transpose; back; ahead)
        abstract
          equal : H.Law → F.read ≡ G₁.read
          equal law = F.read-computes ∙ Eq.From.equal F.chain G₁.chain H.back H.ahead (H.transpose law) ∙ sym G₁.read-computes
