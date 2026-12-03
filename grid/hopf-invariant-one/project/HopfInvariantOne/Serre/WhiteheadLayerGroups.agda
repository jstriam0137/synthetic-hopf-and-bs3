{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Serre.WhiteheadLayerGroups where

-- The top group of an actual Whitehead-tower layer, obtained from two
-- actual homotopy long exact sequences.  Adjacent groups vanish by the
-- proved cover connectivity and truncation bounds.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (πGr)
import Cubical.Homotopy.Group.LES as LES
open import Cubical.HITs.Truncation using (isOfHLevelTrunc)
open import HopfInvariantOne.Serre.HomotopyVanishing
import HopfInvariantOne.Serre.WhiteheadTower as Whitehead
import HopfInvariantOne.Serre.ExactGroupEquivalence as Exact

module Construction {ℓ : Level} (A : Pointed ℓ) where

  module W = Whitehead.Construction A
  module UnitLES (n : ℕ) = LES.πLES (W.truncation-unit (2 + n))
  module StepLES (n : ℕ) = LES.πLES (W.step (2 + n))

  projection-equivalence : (n : ℕ)
    → GroupEquiv (πGr (suc n) (W.Cover (2 + n))) (πGr (suc n) A)
  projection-equivalence n = Exact.Construction.equivalence
    (UnitLES.B→fib n (suc n)) (UnitLES.fib→A n (suc n)) (UnitLES.A→B n (suc n))
    (UnitLES.Ker-fib→A⊂Im-B→fib n (suc n))
    (UnitLES.Ker-A→B⊂Im-fib→A n (suc n))
    (truncated-homotopy-contractible (W.truncated (2 + n)) (3 + n)
      (isOfHLevelSuc (3 + n) (isOfHLevelTrunc (3 + n))))
    (truncated-homotopy-contractible (W.truncated (2 + n)) (2 + n)
      (isOfHLevelTrunc (3 + n)))

  connecting-equivalence : (n : ℕ)
    → GroupEquiv (πGr (suc n) (W.Cover (2 + n))) (πGr n (W.Layer (2 + n)))
  connecting-equivalence n = Exact.Construction.equivalence
    (StepLES.A→B n (suc n)) (StepLES.B→fib n n) (StepLES.fib→A n n)
    (StepLES.Ker-B→fib⊂Im-A→B n n)
    (StepLES.Ker-fib→A⊂Im-B→fib n n)
    (connected-homotopy-contractible (W.Cover (3 + n)) (2 + n)
      (W.cover-connected (3 + n)))
    (connected-homotopy-contractible (W.Cover (3 + n)) (suc n)
      (isConnectedSubtr (3 + n) 1 (W.cover-connected (3 + n))))

  layer-group-equivalence : (n : ℕ)
    → GroupEquiv (πGr (suc n) A) (πGr n (W.Layer (2 + n)))
  layer-group-equivalence n = compGroupEquiv
    (invGroupEquiv (projection-equivalence n)) (connecting-equivalence n)
