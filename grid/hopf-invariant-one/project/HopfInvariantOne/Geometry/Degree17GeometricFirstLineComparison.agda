{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17GeometricFirstLineComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isContr→isProp)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (_∸_; znots)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Geometry.Degree17FiniteSquareStage as Five
import HopfInvariantOne.Geometry.Degree17TopCoordinate as Read
import HopfInvariantOne.Geometry.SphereFiniteBaseWindow as Finite
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate as Coord
import HopfInvariantOne.Algebra.MilnorFirstLinePower as Cobar
import HopfInvariantOne.Algebra.MilnorFirstLineUnique as Unique
import HopfInvariantOne.Algebra.MilnorBigradedGenerators as Gen
import HopfInvariantOne.Algebra.WangBigradedOperations as Ops

-- Concrete injection of the actual geometric source at (1,16) into the
-- normalized Milnor cobar line; every nonzero class maps to the literal h₄.
module At (r : Five.At.Stage.R.RealizationData 59) where
  private module G = Five.At.Stage.R.Chosen 59 r using (module S)
  module Tail {V W U : Pointed₀} (a : V →∙ G.S.next) (b : W →∙ V) (c : U →∙ W) where
    private
      module F = Finite.AfterFirst 58 70 (λ p → znots (cong (_∸ 60) p)) G.S.projection a b c using (module Page)
      module D = HC.Construction F.Page.source
      module C = HC.ShortComplex F.Page.source
      module R = Read.At r
      empty-in = Finite.AfterFirst.initial-relative-contractible 58 71 (λ p → znots (cong (_∸ 60) p)) G.S.projection a b c
      no-boundaries : (u : C.Incoming .fst) → C.incoming .fst u ≡ D.Mg.0g
      no-boundaries u = cong (C.incoming .fst) (isContr→isProp empty-in u _) ∙ IsGroupHom.pres1 (C.incoming .snd)
      module Q = Coord.At F.Page.source R.read R.faithful no-boundaries
      line = compGroupEquiv Coord.binary (Cobar.Construction.equivalence 4)
    source-map : AbGroupHom D.Homology (Ops.At.Source 0)
    source-map = compGroupHom Q.coordinate (GroupEquiv→GroupHom line)
    reflects : (x : D.Homology .fst) →
      source-map .fst x ≡ AbGroupStr.0g (Ops.At.Source 0 .snd) → x ≡ D.Hg.0g
    reflects x p = Q.faithful x D.Hg.0g (isoFunInjective (equivToIso (line .fst)) _ _
      (p ∙ sym (IsGroupHom.pres1 (source-map .snd))))
    to-h₄ : (x : D.Homology .fst) → ¬ (x ≡ D.Hg.0g) → source-map .fst x ≡ Gen.class 4
    to-h₄ x nonzero = Unique.nonzero-is-h 4 (source-map .fst x) (λ p → nonzero (reflects x p))
