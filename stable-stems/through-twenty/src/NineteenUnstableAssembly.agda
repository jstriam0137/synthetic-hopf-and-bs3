{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenUnstableAssembly where

-- Assemble any bounded group of the nineteenth diagonal from
-- its binary chart and the two marked odd factors. The last
-- theorem records the images of all three summands.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (module Torsion; inverse)
open import ChosenCharts using (C; _⊕_)
open import BoundedSuspension using (Bounded)
open import PrimeTransfer using (Reduced)
import FiniteDyadicSplit
import MarkedPrimaryAssembly

Odd = C 11 ⊕ C 3

module At (V : AbGroup ℓ-zero) (r : ℕ) where
  module A = AbGroupStr (snd V)
  module X = FiniteDyadicSplit.For V r
  module B = X.B
  module M (n : ℕ) = Torsion X.G A.+Comm n
  module Pair = MarkedPrimaryAssembly.At.Pair V r 9 3
    (inverse 11 2 6 1 refl) (inverse 3 2 2 1 refl) (inverse 11 3 4 1 refl) using (module Axes; module S)

  module WithOddAxes (Q : Group₀) (finite : Bounded X.G)
    (small : Reduced (2 ^ suc r) X.G) (outside : Pair.S.Outside)
    (u : Reduced 11 X.G) (v : Reduced 3 X.G)
    (p : GroupEquiv (C 11) (M.group 11))
    (t : GroupEquiv Q (M.group 3)) where
    private
      module L = Pair.Axes Q finite small outside u p
        (compGroupEquiv t (Pair.S.Q.chart v)) using (module With)
    module With {P : Group₀} (f : GroupEquiv P X.X.group) where
      open L.With f public using (table; binary; three; value) renaming (other to eleven)

  module Given = WithOddAxes (C 3)
