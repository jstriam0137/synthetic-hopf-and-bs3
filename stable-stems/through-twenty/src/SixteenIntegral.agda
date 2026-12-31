{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenIntegral where

-- The integral sixteenth stable stem. The first coordinate is a
-- choice of η* with η*η independent of κν. The second is read
-- at filtration seven. The exponent is independent of the chart.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import StableStems.Range using (module Stem)

private module SixteenBound where
  -- An integral bound in the sixteenth stem. The entire group is
  -- now 2-primary, on spheres and on the corresponding truncations.
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import StableInduction using (V)
  open import DyadicPowers using (dyadic)
  open import HigherBinary using (module Stem16)
  open import HigherSections using (upper16)
  open import SpectrumCharts using (from-base)
  open import SixteenGenerated using (generated)
  import OddRemoval
  import SixteenOddComplete

  module A = Stem 16
  G = A.G 0
  abstract
    exponent : (x : fst G) → dyadic G 3 x ≡ GroupStr.1g (snd G)
    exponent = OddRemoval.For.kill (V 16) 3 generated Stem16.halves SixteenOddComplete.free

  module Sphere (k : ℕ) where
    module B = OddRemoval.Along 3 (A.stabilize k) exponent
    open B public using (primary) renaming (exponent to eight)

    abstract
      upper : Bound 8 (fst (A.G k))
      upper = B.bound (Stem16.upper k)

  module Section (k : ℕ) where
    module B = OddRemoval.Along 3 (from-base 16 k) exponent
    open B public using (primary) renaming (exponent to eight)

    abstract
      upper : Bound 8 (fst (SpectrumCharts.G 16 k))
      upper = B.bound (upper16 k)

import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; idGroupHom)
open import EighthClassification using (Klein)
open import FiniteBinaryExtensions using (Two)
open import SeparatedQuotients using (bounded)
open import SixteenBinary using (Separated₁₆)
open import SixteenCharts using (module Read)

import SpectrumCharts
import SpectrumPairings

module A = Stem 16
abstract
  separated : Separated₁₆
  separated = bounded 3 (idGroupHom {G = A.G 28}) (SixteenBound.Sphere.eight 28)

module Sphere (k : ℕ) where
  compare : GroupEquiv (A.G k) (A.G 28)
  compare = compGroupEquiv (invGroupEquiv (A.stabilize k)) (A.stabilize 28)
  module R = Read compare

  abstract
    marked : T.∥ R.Chart ∥₁
    marked = R.read separated

    twice : Two (A.G k)
    twice = R.exponent separated

abstract
  sixteenth-stem : (k : ℕ) → T.∥ GroupEquiv Klein (A.G k) ∥₁
  sixteenth-stem k = T.map fst (Sphere.marked k)

module Section (k : ℕ) where
  module R = Read (SpectrumPairings.read 16 k 28)

  abstract
    marked : T.∥ R.Chart ∥₁
    marked = R.read separated

    chart : T.∥ GroupEquiv Klein (SpectrumCharts.G 16 k) ∥₁
    chart = T.map fst marked

    twice : Two (SpectrumCharts.G 16 k)
    twice = R.exponent separated
