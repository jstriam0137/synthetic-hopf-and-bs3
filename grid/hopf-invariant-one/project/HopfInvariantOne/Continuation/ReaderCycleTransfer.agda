{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.ReaderCycleTransfer where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Comparison.Homology as H

record Transfer (A B : H.ShortComplex ℓ-zero) : Type₀ where
  private
    module L = H.Construction A using (Homology; Cycles; class)
    module R = H.Construction B using (Homology; Cycles; class)
  field
    map : AbGroupHom L.Homology R.Homology
    cycles : L.Cycles .fst → R.Cycles .fst
    classes : (z : L.Cycles .fst) → map .fst (L.class z) ≡ R.class (cycles z)
    action : H.ShortComplex.Middle A .fst → H.ShortComplex.Middle B .fst
    middle : (z : L.Cycles .fst) → action (z .fst) ≡ cycles z .fst
