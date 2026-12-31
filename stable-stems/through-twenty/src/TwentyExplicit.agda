{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyExplicit where

-- The twentieth stem, the unstable charts starting on S⁷ and the
-- sphere-spectrum charts all use the same choice at the prime 2.
-- The stable index 24 represents π₆₆(S⁴⁶).
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G)
open import ChosenCharts using (C)
open import KappaNuSquare using (X; κν²)
open import CyclicFactors using () renaming (module Split24 to CRT)
open import TwentyOddChart using (module J)
open import TwentyBinaryChart using (module P)
import TwentyDiagonal
import TwentySelectedRoot as Root

module Diagonal = TwentyDiagonal.With Root.chart

twentieth-stem : (k : ℕ) → GroupEquiv (C 24) (Stem.G 20 k)
twentieth-stem = Diagonal.sphere

section : (k : ℕ) → GroupEquiv (C 24) (G 20 k)
section = Diagonal.section

generator : fst X
generator = fst (fst (twentieth-stem 24)) fone

open Root public using () renaming
  (generator to binary-generator; double to binary-double; fourth to binary-fourth)

ternary-generator : fst X
ternary-generator = fst (fst (Stem.stabilize 20 24)) J.generator

-- Modulo (8, 3) the residues of 9, 12 and 16 are respectively
-- (1, 0), (4, 0) and (0, 1). Read them in the chosen coordinates.
private
  abstract
    multiple : (r : ℕ) → pos r ℤ[ X ]· generator
      ≡ fst (fst (twentieth-stem 24)) (pos r ℤ[ C 24 ]· fone)
    multiple r = sym (homPresℤ· (GroupEquiv→GroupHom (twentieth-stem 24)) fone (pos r))

    nine : fst (fst CRT.chart) (pos 9 ℤ[ C 24 ]· fone) ≡ (fone , fzero)
    nine = CRT.at-multiple 9

    sixteen : fst (fst CRT.chart) (pos 16 ℤ[ C 24 ]· fone) ≡ (fzero , fone)
    sixteen = CRT.at-multiple 16

abstract
  binary : pos 9 ℤ[ X ]· generator ≡ binary-generator
  binary = multiple 9 ∙ cong (fst (fst P.chart)) (cong (fst (fst Diagonal.axes)) nine)
    ∙ Diagonal.binary ∙ Root.realizes

  involution : pos 12 ℤ[ X ]· generator ≡ κν²
  involution = multiple 12 ∙ Diagonal.involution

  ternary : pos 16 ℤ[ X ]· generator ≡ ternary-generator
  ternary = multiple 16 ∙ cong (fst (fst P.chart)) (cong (fst (fst Diagonal.axes)) sixteen)
    ∙ cong (fst (fst (Stem.stabilize 20 24))) Diagonal.cubic
