{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyIntegral where

-- A marked generator at 2 fixes both the sphere chart and all
-- sphere-spectrum charts. The order and kernel calculations only need
-- the existence of a chart. See TwentyExplicit for the chosen generator.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (fone; fzero)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StableStems.Range using (module Stem)
open import ChosenCharts using (C)
open import TwentyBinaryChart using (Chart; marked)
open import TwentyOddChart using (module J) renaming (chart to odd)
import TwentyOddChart
import TwentyBinary as B
import TwentyAssembly

module With (e : Chart) where
  module A = TwentyAssembly.With odd e
  open A public using (sphere; section; axes; involution; binary)
  abstract
    cubic : fst (fst B.splitting) (fst (fst axes) (fzero , fone)) ≡ J.generator
    cubic = A.cubic ∙ TwentyOddChart.marked

abstract
  -- Used before the last halving, in particular in TwentyMarkedDoubles.
  merely-cyclic : (k : ℕ) → T.∥ GroupEquiv (C 24) (Stem.G 20 k) ∥₁
  merely-cyclic k = T.map (λ e → With.sphere e k) marked
