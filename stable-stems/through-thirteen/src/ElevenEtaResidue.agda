{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaResidue where

-- The test factors through the quotient by suspension. Its value
-- at any element of maximal 2-primary order can be evaluated without
-- choosing a lift or either of the remaining charts.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import StableStems.Range using (module Stem)
open import MuProduct using (Eleven; right; module Right)
open import EleventhDescent using (A)
open import ElevenResidue using (C; on-five; mark; onto-five; exact-five; zero-five)
open import ElevenSixths using (SixthRoot)
open import ElevenFourthImage using (descends)
open import ElevenToNine using (read; test; choice)
open import ElevenEtaAxis using (zero)
open import ChosenCharts using (All)
import ElevenJamesResidue as J
import DiagonalCharts as Charts
import NineSplitting
import MarkedLift
open IsGroupHom

private
  module X = GroupStr (snd Eleven)
  opaque
    kills : (x : fst A) → isInKer on-five x → isInKer test x
    kills x p = T.rec (X.is-set _ _) (λ { (v , t) → cong (fst test) (sym t) ∙ zero v })
      (descends x (exact-five x p))

  module Descent = MarkedLift.Descend on-five onto-five test kills

induced : GroupHom C Eleven
induced = Descent.hom

value : fst Eleven
value = fst induced (3 , tt)

Live = ¬ (value ≡ X.1g)

opaque
  along : (x : fst A) → fst test x ≡ fst induced (pos 3 ℤ[ C ]· fst on-five x)
  along x = sym (cong (fst induced) (sym (homPresℤ· on-five x (pos 3)))
    ∙ Descent.along (pos 3 ℤ[ A ]· x)
    ∙ homPresℤ· test x (pos 3)
    ∙ cong (fst test x X.·_) (Right.twice (S₊∙ 13) 20
      (fst (fst (Stem.step 10 0)) (fst right (fst (fst NineSplitting.stable) (fst read x)))))
    ∙ X.·IdR _)

  even : (x : fst A) → Period 252 A x → isInKer test x
  even x p = along x ∙ cong (fst induced) (sym (homPresℤ· on-five x (pos 3))
    ∙ zero-five _ (sym (multiply A x 84 3) ∙ p)) ∙ pres1 (snd induced)

  odd : (x : fst A) → ¬ Period 252 A x → fst test x ≡ value
  odd x u = along x ∙ cong (fst induced) (cases (fst on-five x) refl)
    where
    bad : (i : Fin 6) → fst on-five x ≡ i → Period 3 C i → ⊥
    bad i p q = u (multiply A x 84 3 ∙ exact-five _
      (homPresℤ· on-five x (pos 3) ∙ cong (pos 3 ℤ[ C ]·_) p ∙ q))

    cases : (i : Fin 6) → fst on-five x ≡ i →
      pos 3 ℤ[ C ]· fst on-five x ≡ (3 , tt)
    cases (0 , t) p = Empty.rec (bad (0 , t) p refl)
    cases (1 , t) p = cong (pos 3 ℤ[ C ]·_) p
    cases (2 , t) p = Empty.rec (bad (2 , t) p refl)
    cases (3 , t) p = cong (pos 3 ℤ[ C ]·_) p
    cases (4 , t) p = Empty.rec (bad (4 , t) p refl)
    cases (5 , t) p = cong (pos 3 ℤ[ C ]·_) p
    cases (6 , ())

  unit : (r : SixthRoot) → fst test (fst r) ≡ value
  unit r = along (fst r) ∙ cong (λ z → fst induced (pos 3 ℤ[ C ]· z)) (mark r)

  detect : (x : fst A) → ¬ isInKer test x → Live
  detect x nz q = nz (odd x (λ p → nz (even x p)) ∙ q)

  sufficient : T.∥ Σ[ x ∈ fst A ] ¬ isInKer test x ∥₁ → Live
  sufficient = T.rec (λ _ _ → funExt (λ _ → Empty.isProp⊥ _ _)) (λ { (x , p) → detect x p })

-- With this single propositional input the chart at (16,5)
-- alone gives all the charts, including the one at (15,5).
from-root : Live → SixthRoot → All
from-root live r = Charts.complete (choice (fst r) (λ p → live (sym (unit r) ∙ p)) , r)

from-primary : Live → (x y : fst A) → ¬ Period 252 A x → ¬ Period 168 A y → All
from-primary live x y u v = Charts.complete
  (choice x (λ p → live (sym (odd x u) ∙ p)) , J.pair x y u v)
