{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17EightFirstLine where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_∸_; znots)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17EightRealized as Obs
import HopfInvariantOne.Geometry.Degree17RelationFamily as Family
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.Degree17EightSourceCycle as Zero
import HopfInvariantOne.Geometry.Degree17TopCoordinateGenerator as Top
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Fin
import HopfInvariantOne.Algebra.OneDimensionalDetection as Line
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Geometry.Degree17GeometricFirstLineComparison as Compare
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as H

module At (r : Five.At.Stage.R.RealizationData 59) (s : Obs.At.E.Realization r) where
  private module G = Five.At.Stage.R.Chosen 59 r using (module S)
  private module V = EM.Stage {L = Family.coordinates} (s .fst) using (next; projection)
  module Tail {W U : Pointed₀} (b : W →∙ V.next) (c : U →∙ W) where
    private
      module F = Fin.AfterFirst 58 70 (λ p → znots (cong (_∸ 60) p)) G.S.projection V.projection b c using (module Page)
      module D = F.Page.Differential.SH
      module C = HC.ShortComplex F.Page.source
      module Q = Compare.At.Tail r V.projection b c using (source-map; to-h₄)
      module T = Top.At r using (generator; nonzero)
      source-cycle : D.Cycles .fst
      source-cycle = T.generator , Zero.At.With.source-cycles r s T.generator
      boundary-zero = Fin.AfterFirst.initial-relative-contractible 58 71 (λ p → znots (cong (_∸ 60) p))
         G.S.projection V.projection b c
    h₄ : D.Homology .fst
    h₄ = D.class source-cycle
    nonzero : ¬ (h₄ ≡ D.Hg.0g)
    nonzero p = T.nonzero (cong fst (Line.NoBoundaries.faithful F.Page.source
      (λ x → cong (C.incoming .fst) (isContr→isProp boundary-zero x _) ∙ IsGroupHom.pres1 (C.incoming .snd))
      source-cycle p))
    cobar-value : Q.source-map .fst h₄ ≡ H.class 4
    cobar-value = Q.to-h₄ h₄ nonzero
