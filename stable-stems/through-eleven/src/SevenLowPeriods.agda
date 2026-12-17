{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenLowPeriods where

-- The odd and even steps of the projective induction use adjacent
-- groups of S³. All five exponents are prime to seven.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (eight-three; nine-three; ten-three)
open import LowClassification using (eleven-three)
open import MuClassification using (twelve-three)
import NineJamesFour as Four

S : ℕ → Group₀
S n = π'Gr n (S₊∙ 3)

Period : ℕ → ℕ → Type₀
Period n k = (x : fst (S n)) → pos k ℤ[ S n ]· x ≡ 1π' (suc n)

abstract
  eight : Period 7 2
  eight = Chart.period 1 (S 7) eight-three

  nine : Period 8 3
  nine = Chart.period 2 (S 8) nine-three

  ten : Period 9 15
  ten = Chart.period 14 (S 9) ten-three

  eleven : Period 10 2
  eleven = Chart.period 1 (S 10) eleven-three

  twelve : Period 11 2
  twelve x = T.rec (ST.squash₂ _ _) (λ e →
    Four.Mark.exponent (S 11) (fst (fst e) ((1 , tt) , (0 , tt))) (e , refl) x) twelve-three
