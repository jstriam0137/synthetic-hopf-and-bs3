{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenEightOnto where

-- The two charts in diagonal sixteen exhaust the previous
-- boundary. In particular every class on S⁹ in diagonal
-- seventeen desuspends to S⁸.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; compIso; invIso; idIso; isoToEquiv)
open import Cubical.Foundations.Equiv using (compEquiv)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (prodIso)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import EightLetterComparison using (extension)
open import FifteenNinth using (correction)
open import SixteenEightChart using (P; Q)
open import SixteenSelectedCharts using (twenty-four-eight)
open import SixteenMiddle using (Four; twenty-five-nine)
open import SeventeenEighthPassage using (E₈; module On)

private
  pair = invIso (Iso-Fin×Fin-Fin· {2} {2})
  cube : Iso (Fin 8) (fst P)
  cube = compIso (invIso (Iso-Fin×Fin-Fin· {2} {4})) (prodIso idIso pair)

  four : Iso (Fin 16) (fst Q)
  four = compIso (invIso (Iso-Fin×Fin-Fin· {2} {8})) (prodIso idIso cube)

  all : Iso (Fin 128) (fst (P ⊕ Q))
  all = compIso (invIso (Iso-Fin×Fin-Fin· {8} {16})) (prodIso cube four)

  previous : Iso (Fin 16) (fst Four)
  previous = compIso (invIso (Iso-Fin×Fin-Fin· {8} {2}))
    (prodIso (compIso (invIso (Iso-Fin×Fin-Fin· {4} {2})) (prodIso pair idIso)) idIso)

  small : Bound 8 (fst (Stem.G 9 6))
  small = equivalence-bound
    (compEquiv (isoToEquiv cube) (fst (All.nine complete 6))) (fin-bound 8)

abstract
  onto : isSurjective E₈
  onto y = T.rec T.squash₁ (λ { (h , p) → On.Given.onto h p
    (Chart.period 1 _ (first 19)) (Chart.period 1 _ (second-stem 18)) (correction h p)
    (compEquiv (isoToEquiv all) (fst twenty-four-eight))
    (compEquiv (isoToEquiv previous) (fst twenty-five-nine)) small y }) extension
