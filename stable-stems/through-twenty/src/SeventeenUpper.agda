{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenUpper where

-- The odd-primary calculation now suffices to specialize the
-- four-factor estimate to the full group.

open import Cubical.Foundations.Prelude
open import StableStems.Range using (module Stem)

private module SeventeenBound where
  -- An integral bound in the seventeenth stem. The entire group is
  -- now 2-primary, on spheres and on the corresponding truncations.

  open import SeventeenGenerated using (generated)

  private module SeventeenOdd where
    -- Odd torsion vanishes on the seventeenth stable diagonal.
    open import Cubical.Data.Nat using (ℕ; suc; _·_)
    open import PrimaryVanishing using (Free)
    open import OddTorsionTest using (module At)
    import SeventeenCubic
    import SeventeenOddPrimes as P

    module R = Stem 17 using (G)

    abstract
      stable : (k r : ℕ) → Free (suc (2 · r)) (R.G k)
      stable k = At.vanish (R.G k) (λ p u v w → P.Away.stable p u v w generated k)
        (SeventeenCubic.stable k) (P.Five.stable generated k)

  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import StemThree.FiniteFamilyBound using (Bound)
  open import StableInduction using (V)
  open import DyadicPowers using (dyadic)
  open import HigherBinary using (module Stem17)
  open import HigherSections using (upper17)
  open import SpectrumCharts using (from-base)
  import OddRemoval

  module A = Stem 17 using (G; stabilize)
  G = A.G 0
  abstract
    exponent : (x : fst G) → dyadic G 7 x ≡ GroupStr.1g (snd G)
    exponent = OddRemoval.For.kill (V 17) 7 generated Stem17.halves (SeventeenOdd.stable 0)

  module Sphere (k : ℕ) where
    module B = OddRemoval.Along 7 (A.stabilize k) exponent
    open B public using (primary) renaming (exponent to dyadic-bound)

    abstract
      upper : Bound 128 (fst (A.G k))
      upper = B.bound (Stem17.upper k)

  module Section (k : ℕ) where
    module B = OddRemoval.Along 7 (from-base 17 k) exponent
    open B public using (primary) renaming (exponent to dyadic-bound)

    abstract
      upper : Bound 128 (fst (SpectrumCharts.G 17 k))
      upper = B.bound (upper17 k)

open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom; invGroupEquiv)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (group-equiv-bound)
open import StableTower using (exists₁₂)
open import TowerEstimate using (Separated)
open import SeparatedQuotients using (bounded)
import SpectrumCharts

import SeventeenEstimate
import SixteenSource

module A = Stem 17
G = A.G 27
abstract
  separated : Separated (idGroupHom {G = G})
  separated = bounded 7 (idGroupHom {G = G}) (SeventeenBound.Sphere.dyadic-bound 27)

  bound : Bound 16 (fst G)
  bound = T.rec (isPropBound _ _) (λ t → SeventeenEstimate.Over.bound t separated
    (SixteenSource.Over.source t) (SixteenSource.Over.missing t)) exists₁₂

  base : Bound 16 (fst (A.G 0))
  base = group-equiv-bound (invGroupEquiv (A.stabilize 27)) bound

  sphere : (k : ℕ) → Bound 16 (fst (A.G k))
  sphere k = group-equiv-bound (A.stabilize k) base

  section : (k : ℕ) → Bound 16 (fst (SpectrumCharts.G 17 k))
  section k = group-equiv-bound (SpectrumCharts.from-base 17 k) base
