{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ChosenNinthCube where

-- The fixed ninth-stem table and the Moore-dependent tables share
-- both product axes. The first is ν³, which is all the Whitehead
-- column computation requires.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import SplitKernel using (a₁)
open import MuClassification using (exists)
open import MuProduct using (cube-axis; ν³)
open import RimProjection using (complete)
import NineClassification
import NinthCharts
import LiftChartSection

private module N = NinthCharts.Charts (fst (LiftChartSection.recover complete))
open N public using (basis; at; first; second; third)

abstract
  cube : fst (fst basis) a₁ ≡ ν³
  cube = T.rec (S.squash₂ _ _) (λ c → first ∙ sym (NineClassification.first c) ∙ cube-axis c) exists
