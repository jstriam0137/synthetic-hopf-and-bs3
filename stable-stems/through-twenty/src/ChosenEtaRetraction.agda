{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ChosenEtaRetraction where

-- The first two axes of the chosen ninth-stem chart are ην̄ and
-- η(ση). Dropping the third coordinate gives a retraction of η.
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties
open import StableStems.Range using (module Stem)
open import SplitKernel using (Klein; Cube; a₁; a₂; e₁; e₂)
open import RimProjection using (complete)
open import NineProducts using (by-η)
import LiftChartSection
import NinthCharts
import EighthClassification as E
import EightColumnMaps

private
  module N = NinthCharts.Charts (fst (LiftChartSection.recover complete)) using (basis; first; second)
  project : GroupHom Cube Klein
  fst project (i , j , _) = i , j
  snd project = makeIsGroupHom λ _ _ → refl
  read = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv N.basis)) project
  axes = compGroupHom (GroupEquiv→GroupHom E.stable) (compGroupHom by-η read)

  abstract
    first : fst axes e₁ ≡ e₁
    first = cong (fst read) (cong (fst by-η) E.first ∙ sym N.first)
      ∙ cong (fst project) (retEq (fst N.basis) a₁)

    second : fst axes e₂ ≡ e₂
    second = cong (fst read) (cong (fst by-η) E.second ∙ sym N.second)
      ∙ cong (fst project) (retEq (fst N.basis) a₂)

retract : GroupHom (Stem.G 9 0) (Stem.G 8 0)
retract = compGroupHom read (GroupEquiv→GroupHom E.stable)

abstract
  section : (x : fst (Stem.G 8 0)) → fst retract (fst by-η x) ≡ x
  section x = let t = secEq (fst E.stable) x
    in cong (fst (compGroupHom by-η retract)) (sym t)
      ∙ cong (fst (fst E.stable)) (EightColumnMaps.At.agree axes idGroupHom
        first second (invEq (fst E.stable) x)) ∙ t
