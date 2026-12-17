{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveLow where

private
  module FiveMoore where
    -- The two-cell quotient in dimensions nine and ten cannot contribute
    -- 5-torsion to π₁₃. The incidence between the two cells is immaterial.
    open import Cubical.Foundations.Prelude
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Group.Base using (π'Gr)
    open import StemSeven.CircleExponents using (Exponent)
    open import StemSeven.Cyclic120 using (module Chart)
    open import StableStems.Third using (third-stem)
    open import StableStems.Vanishing using (fourth-stem)
    import MooreExponent

    abstract
      bound : (g : S₊ 9 → S₊ 9) → Exponent 24 (π'Gr 12 (P.cofib∙ g))
      bound = MooreExponent.At.bound 8 11 24 (4 , refl)
        (Chart.period 23 (π'Gr 11 (S₊∙ 9)) (third-stem 4)) (fourth-stem 3)

-- The two-cell quotient at five has replaced the factor 15 in
-- the old skeletal estimate. All factors below are prime to five.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.FourthStem using (eta-onto)
open import StemSeven.CircleExponents using (four; five; seven)
open import StemSeven.TripleSix using (twelve)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import SevenIncidence using (Long; stages)
import SevenLowPeriods as H
open import CellPowers using (Period; step; sphere)
import FiveFiltration

G = π'Gr 13 (S₊∙ 3)

private
  module On (s : Long) where
    open Enhanced (Long.e s) using (a₃; a₄; a₅; a₆; a₇)
    module F = FiveFiltration.On s

    abstract
      kill : Period 576 (P.cofib a₇)
      kill = step 6 192 3 a₇ (step 5 96 2 a₆ (step 4 48 2 a₅
        (step 3 4 12 a₄ (step 2 2 2 a₃ (sphere 2 2 four) five) twelve)
        (seven eta-onto)) H.eight) H.nine

    module A = F.At 576 kill (FiveMoore.bound F.B.g)
      (Chart.period 1 _ (second-stem 7)) (Chart.period 1 _ (first 9))

abstract
  bound : (x : fst G) → pos 672 ℤ[ G ]· (pos 576 ℤ[ G ]· x) ≡ 1π' 14
  bound x = T.rec (ST.squash₂ _ _) (λ t → On.A.bound t x) stages

  zero : (x : fst G) → pos 5 ℤ[ G ]· x ≡ 1π' 14 → x ≡ 1π' 14
  zero x p = sym (snd (inverse 5 672 3 403 refl) G x p)
    ∙ cong (pos 3 ℤ[ G ]·_) (cong (pos 672 ℤ[ G ]·_)
      (sym (snd (inverse 5 576 1 115 refl) G x p)
        ∙ Cubical.Algebra.Group.Base.GroupStr.·IdR (snd G) _) ∙ bound x)
    ∙ rUnitℤ· G (pos 3)
