{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenCanonicalTwo where

-- The two-primary chart is independent of every defining system.
-- The integral charts from S⁷ onward need only the cubic root.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StableStems.Range using (module Stem)
open import ElevenCanonical public
open import ElevenComplete using (Root; module Two)
import ElevenComplete as C
import HigherStems as All
import SpectrumCharts as Sections
import SphereThroughEleven as Spectrum

d : fst (Stem.G 11 0)
d = fst candidate

module At (k : ℕ) where
  module S = Two.Stable k
  module P = Two.Spectrum k

  stable : GroupEquiv (ℤGroup/ 8) S.Eight.group
  stable = S.marked candidate

  spectrum : GroupEquiv (ℤGroup/ 8) P.Eight.group
  spectrum = P.marked candidate

  abstract
    stable-one : fst (fst (fst stable) (1 , tt)) ≡ fst (fst (Stem.stabilize 11 k)) d
    stable-one = S.one candidate

    spectrum-one : fst (fst (fst spectrum) (1 , tt)) ≡ fst (fst (Sections.from-base 11 k)) d
    spectrum-one = P.one candidate

module Integral (w : Root) where
  open All.UnstableEleven.With candidate w public using (seven; eight; nine; ten; eleven; twelve)

  generator : fst (Stem.G 11 0)
  generator = C.generator candidate w

  stable : (k : ℕ) → GroupEquiv (ℤGroup/ 504) (Stem.G 11 k)
  stable k = C.Stable.marked k candidate w

  spectrum : (k : ℕ) → GroupEquiv (ℤGroup/ 504) (Sections.G 11 k)
  spectrum k = C.Spectrum.marked k candidate w

  abstract
    at-one : (k : ℕ) → fst (fst (stable k)) (1 , tt) ≡ fst (fst (Stem.stabilize 11 k)) generator
    at-one k = C.Stable.at-one k candidate w
