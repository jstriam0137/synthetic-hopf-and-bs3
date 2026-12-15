{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EleventhStemCandidate where

-- Closed inhabitation of the Toda bracket <225 sigma, 16, 9 nu>,
-- eightfold annihilation of every member, and an eta-square factorization
-- of four times every member. The ninth-stem companion is killed by two;
-- four times each eleventh candidate is an extension image of a fixed
-- marked Moore-space class. Detection of that image remains an input.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as PT
open import HigherStems.ExistingHopfOrders using (third-period; seventh-period)
open import HigherStems.Eleventh public using (left; middle; right; representative; Candidate; module Bracket)
import HigherStems.Eleventh as Eleven
open import HigherStems.EleventhOrder public using (class-at)
import HigherStems.EleventhOrder as Order
open import HigherStems.EleventhChoices public using (right-nulls-equal; same-left)
open import HigherStems.EleventhEtaFactor public
  using (module Companion; eta-right; eta-tail; eta-square;
    companion-representative; companion-right-zero; product-representative;
    four-factors)
  renaming (product to companion-product)
open import HigherStems.CompanionOrder public using ()
  renaming (two to two-companion; two-member to two-companion-member;
    two-representative to two-companion-representative)
open import HigherStems.CompanionMoore public using (four-through-marked)
  renaming (image to moore-image; value to moore-value; Moore to CompanionMooreSpace)
open import HigherStems.CompanionReadout public
  using (ReflectsZeroAt24; reflects-from-homotopy; module Tower)
open import HigherStems.PrimaryDetectionObstruction public
  using (ninth-sq10-zero; eleventh-sq12-zero; no-ninth-witness; no-eleventh-witness)

module Closed = Eleven.WithPeriods third-period seventh-period
module Bound = Order.WithPeriods third-period seventh-period

open Closed public using (left-zero; right-zero)
open Bound public using (eight-representative; eight-member; eight; eight-at)

exists : PT.∥ Candidate ∥₁
exists = Closed.exists

companion-exists : PT.∥ Companion.Candidate ∥₁
companion-exists = Companion.from-null-classes Closed.left-zero companion-right-zero
