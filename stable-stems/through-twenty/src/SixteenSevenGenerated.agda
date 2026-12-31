{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSevenGenerated where

-- Generation in the sixteenth diagonal on S⁷ from the two preceding charts.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Nat.Order using (≤-+-transʳ; <-irrefl)
import Cubical.Data.Empty as ⊥
import Cubical.HITs.PropositionalTruncation as T
open import StableStems.ClassicalLow using (first)
open import SecondStem using (second-stem)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import UnstableClient using (thirteen-seven; fourteen-seven)
open import EighthClassification using (fifteen-seven)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import ThirteenOctonionic using (twenty-seven)
open import TwelfthIntegral using (seven)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import FiniteStableGroups using (along; finite; contractible)
open import FiniteUnstableGeneration using (module Sphere; mere; _⊗_)
open import GeneratedFrames using (Generated)

open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
module F = Sphere 5
V = F.G 16
G₁₄ = (C 8 ⊕ C 4) ⊕ C 3
G₁₅ = (C 2 ⊕ C 2) ⊕ ((C 8 ⊕ C 2) ⊕ C 3 ⊕ C 5)
Previous₁₄ = T.∥ GroupEquiv G₁₄ (π'Gr 20 (S₊∙ 7)) ∥₁
Previous₁₅ = T.∥ GroupEquiv G₁₅ (π'Gr 21 (S₊∙ 7)) ∥₁

private
  module A = All complete
  two = finite 2
  K = two ⊗ two
  P = two ⊗ K

module At (a : Previous₁₄) (b : Previous₁₅) where
  charts : F.Inputs 16
  charts 0 _ = along (fst (first 4)) two
  charts 1 _ = along (fst (second-stem 3)) two
  charts 2 _ = along (fst (third-stem 2)) (finite 24)
  charts 3 _ = contractible (fourth-stem 1)
  charts 4 _ = contractible (fifth-stem 0)
  charts 5 _ = along (fst thirteen-seven) two
  charts 6 _ = along (fst fourteen-seven) (finite 120)
  charts 7 _ = along (fst fifteen-seven) P
  charts 8 _ = along (fst A.sixteen-seven) (P ⊗ two)
  charts 9 _ = along (fst A.seventeen-seven) (finite 8 ⊗ two ⊗ finite 3)
  charts 10 _ = along (fst A.eighteen-seven) (two ⊗ finite 504)
  charts 11 _ = contractible seven
  charts 12 _ = along (fst twenty-seven) (finite 3 ⊗ two)
  charts 13 _ = mere (T.map fst a) ((finite 8 ⊗ finite 4) ⊗ finite 3)
  charts 14 _ = mere (T.map fst b) (K ⊗ ((finite 8 ⊗ two) ⊗ finite 3 ⊗ finite 5))
  charts (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc j))))))))))))))) p =
    ⊥.rec (<-irrefl (≤-+-transʳ {m = 17} {k = j} p))

abstract

  generated : Previous₁₄ → Previous₁₅ → Generated V
  generated a b = F.generated 16 (At.charts a b)
