{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayTargetRepresentatives where

-- Literal weight-four representatives of genuine E₂ classes, including
-- their difference. A nonzero leading class excludes a primitive in
-- F₅, which is the low end of the bounded descent argument.
open import Cubical.Foundations.Prelude

module Data (Filtered Gr Cycles First SecondCycles Second : Type₀)
  (project : Filtered → Gr) (representative : Cycles → Gr)
  (first-class : Cycles → First) (leading : SecondCycles → First)
  (second-class : SecondCycles → Second) where
  record Target : Type₀ where
    field
      cochain : Filtered
      top : Cycles
      represents : representative top ≡ project cochain
      cycle : SecondCycles
      leads : leading cycle ≡ first-class top
  open Target public
  value : Target → Second
  value x = second-class (cycle x)
