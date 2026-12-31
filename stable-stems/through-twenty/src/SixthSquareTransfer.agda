{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthSquareTransfer where

-- The two tests ask for the same nonzero involution, viewed on
-- opposite sides of E₆. Every element of its kernel is 3-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import FourteenFifthBounds using (six)
open import FourteenOddDouble using (A₆; A₇; E₆)
open import ThreeByThree using (Period)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import UnstableClient using (thirteen-six; thirteen-six-suspension)
open import HopfLiftDesuspension using (suspend-composite-at)
open import StablePrecomposition using (module StableRight)
import FourteenthSixAxis as Six
import FourteenthHopfAxis as Seven
import SevenLiftClass
import SixthBinaryInjection
open ST using (∣_∣₂)

private
  U = π'Gr 12 (S₊∙ 6)
  V = π'Gr 13 (S₊∙ 7)
  module C = Chart 59 U thirteen-six
  next = suspMapπ'Hom {A = S₊∙ 6} 12
  pre = StableRight.precompose 7 5 (σ 5) (S₊∙ 7)
  b = pos 6 ℤ[ A₆ ]· Six.axis

  abstract
    natural : (x : fst U) → fst E₆ (ST.map (_∘∙ σ 4) x) ≡ fst pre (fst next x)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ∣_∣₂ (suspend-composite-at 12 19 g (σ 4))

    involution : Period 2 A₆ b
    involution = sym (multiply A₆ Six.axis 2 6) ∙ six Six.axis

abstract
  double : fst E₆ Six.axis ≡ pos 2 ℤ[ A₇ ]· Seven.axis
  double = natural C.generator ∙ cong (fst pre) thirteen-six-suspension
    ∙ homPresℤ· pre SevenLiftClass.σ′ (pos 2)

  transfer : fst E₆ b ≡ pos 12 ℤ[ A₇ ]· Seven.axis
  transfer = homPresℤ· E₆ Six.axis (pos 6) ∙ cong (pos 6 ℤ[ A₇ ]·_) double
    ∙ sym (multiply A₇ Seven.axis 6 2)

  forward : ¬ Period 6 A₆ Six.axis → ¬ Period 12 A₇ Seven.axis
  forward n t = n (sym (snd (inverse 2 3 1 1 refl) A₆ b involution)
    ∙ cong (pos 1 ℤ[ A₆ ]·_) (SixthBinaryInjection.kernel b (transfer ∙ t)) ∙ rUnitℤ· A₆ (pos 1))

  backward : ¬ Period 12 A₇ Seven.axis → ¬ Period 6 A₆ Six.axis
  backward n t = n (sym transfer ∙ cong (fst E₆) t ∙ IsGroupHom.pres1 (snd E₆))
