{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.BinaryEdgeEndpoints where

-- Turn the actual generator-row/bit-column degree into the difference
-- of the two endpoint powers, with orientation and parity checked.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
import HopfInvariantOne.Algebra.MilnorInternalGrading as G
import HopfInvariantOne.Algebra.MilnorCoassociativity as Powers
import HopfInvariantOne.Algebra.MayBinaryWeight as W
import HopfInvariantOne.Algebra.BinaryEdgeDegrees as E
import HopfInvariantOne.Algebra.LucasParity as Lucas
open import HopfInvariantOne.Algebra.BooleanReflection using (odd)

Cell = ℕ × ℕ
start : Cell → ℕ
start = snd
end : Cell → ℕ
end (j , t) = suc j + t
degree : Cell → ℕ
degree = E.edgeDegree

power-add : (a b : ℕ) → twoPower (a + b) ≡ twoPower a · twoPower b
power-add zero b = sym (N.·-identityˡ _)
power-add (suc a) b = cong₂ _+_ (power-add a b) (power-add a b) ∙ N.·-distribʳ (twoPower a) (twoPower a) (twoPower b)

advances : (c : Cell) → start c < end c
advances (j , t) = suc-≤-suc ≤SumRight

endpoint : (c : Cell) → degree c + twoPower (start c) ≡ twoPower (end c)
endpoint (j , t) = N.+-comm (E.edgeDegree (j , t)) (twoPower t)
  ∙ cong (_· twoPower t) (G.xiDegree-plus-one (suc j) ∙ Powers.twoPower-agrees (suc j))
  ∙ sym (power-add (suc j) t)

odd-at-zero : (j : ℕ) → odd (degree (j , 0)) ≡ true
odd-at-zero j = cong odd (N.·-identityʳ _ ∙ cong suc (sym (W.double-as-add (G.xiDegree j)))) ∙ Lucas.odd-odd-double (G.xiDegree j)
even-at-positive : (j t : ℕ) → odd (degree (j , suc t)) ≡ false
even-at-positive j t = cong odd (sym (N.·-distribˡ (G.xiDegree (suc j)) (twoPower t) (twoPower t)) ∙ sym (W.double-as-add (degree (j , t)))) ∙ Lucas.odd-double (degree (j , t))

private
  rearrange : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  rearrange a b c d = solveℕ!
  rearrange3 : (a b c d e f : ℕ) → (a + b) + ((c + d) + (e + f)) ≡ (a + (c + e)) + (b + (d + f))
  rearrange3 a b c d e f = solveℕ!

two-endpoints : (a b : Cell) → twoPower (end a) + twoPower (end b) ≡ (degree a + degree b) + (twoPower (start a) + twoPower (start b))
two-endpoints a b = cong₂ _+_ (sym (endpoint a)) (sym (endpoint b)) ∙ rearrange (degree a) (twoPower (start a)) (degree b) (twoPower (start b))
three-endpoints : (a b c : Cell) → twoPower (end a) + (twoPower (end b) + twoPower (end c))
  ≡ (degree a + (degree b + degree c)) + (twoPower (start a) + (twoPower (start b) + twoPower (start c)))
three-endpoints a b c = cong₂ _+_ (sym (endpoint a)) (cong₂ _+_ (sym (endpoint b)) (sym (endpoint c))) ∙ rearrange3 (degree a) (twoPower (start a)) (degree b) (twoPower (start b)) (degree c) (twoPower (start c))
