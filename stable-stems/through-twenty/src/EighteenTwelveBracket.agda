{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTwelveBracket where

-- The common S¹² Toda bracket before correcting its James value.
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; -Π)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import HigherStems.ScalarComposition using (degree)
open import LowProducts using (ν)
import HigherStems.Toda as Toda

a = ν 7
b = σ 6
c = σ 13
d = -Π (degree 21 252)
module P = Toda.Bracket a (b ∘∙ d) c
M = π'Gr 29 (S₊∙ 12)
