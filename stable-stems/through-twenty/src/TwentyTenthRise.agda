{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyTenthRise where

-- The same double is visible for the bracket one stage below
-- its stable range. Only the stable class of the last entry matters.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import SuspensionComposition using (S; raise; iterate)
open import ThreeByThree using (Period)
open import DyadicScale using (doubles)
open import LowProducts using (ν; η)
open import SuspendedEtaChain using (η₃)
open import HopfWitnesses using () renaming (ν to ν₄)
open import KappaNuSquare using (X; κν²; nonzero)
open import DyadicPowers using (module Op)
open import TwentyHalfProduct using (κη)
open import TwentySixthEntry using (x; on-representative)
open import TwentyHalfReverse using (ν₄₆; η₄₉)
open import ReadSuspensions using (on-map)
import TwentyHalfReverse
import HigherStems.Toda as Toda
import IndexedSuspensions as I
import TodaCongruence as C
import StableTodaLift
open ST using (∣_∣₂)

up = iterate 29 9 36
module At (a : S₊∙ 29 →∙ S₊∙ 14) (t : ∣ raise 28 13 32 a ∣₂ ≡ κη) where
  module B = Toda.Bracket (ν 5) (η 10) a
  private
    module R = StableTodaLift.Raise (ν 5) (η 10) a using (even)
    f = raise 12 9 36 (ν 5)
    b = raise 13 12 36 (η 10)
    c = raise 28 13 36 a
    abstract
      left : f ≡ ν₄₆
      left = sym (I.Maps.unpack 48 45 _ _ (I.combine 6 3 6 36 ν₄))

      mid : b ≡ η₄₉
      mid = sym (I.Maps.unpack 49 48 _ _ (I.combine 3 2 10 36 η₃))

      last : (g : S₊∙ 18 →∙ S₊∙ 3) → ∣ g ∣₂ ≡ x →
        ∣ c ∣₂ ≡ ∣ raise 17 2 47 g ∣₂
      last g p = cong ∣_∣₂ (I.Maps.unpack 64 49 _ _ (I.combine 28 13 32 4 a))
        ∙ sym (on-map 60 45 4 (raise 28 13 32 a))
        ∙ cong (fst (iterate 60 45 4)) (t ∙ sym (on-representative g p))
        ∙ on-map 60 45 4 (raise 17 2 43 g)
        ∙ cong ∣_∣₂ (sym (I.Maps.unpack 64 49 _ _ (I.combine 17 2 43 4 g)))

      at : (g : S₊∙ 18 →∙ S₊∙ 3) → ∣ g ∣₂ ≡ x →
        (v : B.Classes) → B.Member v → Op.twice X (fst up v) ≡ κν²
      at g p v m = TwentyHalfReverse.At.double g (on-representative g p) (fst up v)
        (C.At.respects f ν₄₆ b η₄₉ c (raise 17 2 47 g)
          (cong ∣_∣₂ left) (cong ∣_∣₂ mid) (last g p) (fst up v) (R.even 18 v m))

  abstract
    double : (v : B.Classes) → B.Member v → Op.twice X (fst up v) ≡ κν²
    double v m = ST.elim {B = λ y → y ≡ x → Op.twice X (fst up v) ≡ κν²}
      (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      (λ g p → at g p v m) x refl

    long : (v : B.Classes) → B.Member v → ¬ Period 2 X (fst up v)
    long v m q = nonzero (sym (double v m) ∙ doubles X 1 (fst up v) ∙ q)
