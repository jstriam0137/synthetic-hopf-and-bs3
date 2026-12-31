{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenThirdIntegral where

-- Assemble π₁₇(S³) integrally with just its 3-torsion still unknown.
-- The same factor occurs in π₁₇(S²) and π₁₈(S⁴).
open import Cubical.Foundations.Prelude
import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquivDirProd)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimeTransfer using (Reduced)
open import FourteenThirdCircle using (G)
open import FourteenThirdBound public using (P) renaming (C₃ to ternary)
open import FourteenEpsilonAxis using (x; y; A)
open import UnstableClient using (quaternionic; first; fourth-stem; fifth-stem; seven-three)
open import ChosenCharts using (C; _⊕_; module All)
open import RimProjection using (complete)
open import ThirteenLow using (module Hopf)
import FourteenThirdBinary as B
import FourteenThirdOdd as O
import FourteenThirdUpper as U
import FourteenThirdBound as D

abstract
  reduced₂ : Reduced 2 G
  reduced₂ v t = B.cancel _ (homPresℤ· B.H v (pos 2) ∙ double) t
    where
    double : pos 2 ℤ[ A ]· fst B.H v ≡ 1π' 17
    double = T.rec (S.squash₂ _ _) (Sum.rec
      (λ e → cong (pos 2 ℤ[ A ]·_) e ∙ rUnitℤ· A (pos 2))
      (λ e → cong (pos 2 ℤ[ A ]·_) (e ∙ sym B.value) ∙ sym (homPresℤ· B.H x (pos 2))
        ∙ cong (fst B.H) B.twice ∙ IsGroupHom.pres1 (snd B.H))) (B.cases v)

  exponent : Exponent 30 G
  exponent = D.With.exponent reduced₂ (Chart.period 1 _ seven-three) O.Five.order
    (U.six (fourth-stem 5) (fifth-stem 4))
    (λ z → GroupStr.·IdR (snd (π'Gr 15 U.Seven.Y)) z ∙ O.Seven.none z)
    (U.eight (Chart.period 1 _ (first 12)))

  reduced₃ : Reduced 3 G
  reduced₃ v t = sym (snd (inverse 3 10 1 3 refl) G (pos 3 ℤ[ G ]· v) t)
    ∙ GroupStr.·IdR (snd G) _ ∙ sym (multiply G v 10 3) ∙ exponent v

  seventeen-three : T.∥ GroupEquiv P G ∥₁
  seventeen-three = T.map (D.Split.chart exponent B.torsion) O.five

  seventeen-two : T.∥ GroupEquiv P (π'Gr 16 (S₊∙ 2)) ∥₁
  seventeen-two = T.map (λ e → compGroupEquiv e (Hopf.chart 14)) seventeen-three

  eighteen-four : T.∥ GroupEquiv ((C 2 ⊕ C 504) ⊕ P) (π'Gr 17 (S₊∙ 4)) ∥₁
  eighteen-four = T.map (λ e → compGroupEquiv
    (GroupEquivDirProd (All.eighteen-seven complete) e) (quaternionic 16)) seventeen-three
