{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddWordRange where

-- For the double suspension out of S^(3+g) in stem 1+t, the
-- comparison requires exactly the word lengths through
-- 1 + floor((4+t)/(4+g)). Compute the interval and its final
-- partial block once, independently of the chosen stem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; isSetℕ; isEvenT; isPropEvenOrOdd; evenOrOdd; module PlusBis)
open import Cubical.Data.Nat.Order using (pred-≤-pred; _≤_)
open import Cubical.Data.Nat.Mod using (_mod_; mod<; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣; -ₕ^-gen)
open import StemSeven.TorsionTransfer using (Inverse; compose)
open import MultipleLift using (Divides)
open import PrimaryVanishing using (Free)
open import RelativeMultiple using (Divisible)
open import LoopDetection using (Killed)
import WordIntervals
import DoubleWordRange
import WordDivision
import PrimaryVanishing

Factors : ℕ → ℕ → Type₁
Factors p zero = Unit*
Factors p (suc j) = Inverse p (2 + j) × Factors p j

one : {p : ℕ} → Inverse p 2 → Factors p 1
one u = u , tt*

two : {p : ℕ} → Inverse p 2 → Inverse p 3 → Factors p 2
two u v = v , one u

three : {p : ℕ} → Inverse p 2 → Inverse p 3 → Factors p 3
three u v = compose {m = 2} {n = 2} u u , two u v

four : {p : ℕ} → Inverse p 2 → Inverse p 3 → Inverse p 5 → Factors p 4
four u v w = w , three u v

five : {p : ℕ} → Inverse p 2 → Inverse p 3 → Inverse p 5 → Factors p 5
five u v w = compose {m = 2} {n = 3} u v , four u v w

private
  abstract
    reorder : (g j n : ℕ) → n + suc ((4 + g) + j · (4 + g)) ≡
      5 + ((n + (4 + g) · j) + g)
    reorder g j n = solveℕ!

    commute : (m : ℕ) → isEvenT m → {A : Type₀} (x y : coHom m A) → x ⌣ y ≡ y ⌣ x
    commute m e {A} x y = gradedComm-⌣ m m x y
      ∙ cong (λ z → -ₕ^-gen m m z (evenOrOdd m)
          (subst (λ j → coHom j A) (PlusBis.+'-comm m m) (y ⌣ x)))
          (isPropEvenOrOdd m (evenOrOdd m) (inl e))
      ∙ cong (λ q → subst (λ j → coHom j A) q (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm m m) refl)
      ∙ transportRefl _

module At (t g p : ℕ) (even : isEvenT (4 + g)) where
  d = 4 + g
  r = t + g
  j = quotient (4 + t) / d
  n = (4 + t) mod d
  module A = DoubleWordRange.At g r p
  module S = A.S
  E² = A.V.E

  private
    module Block (H : AbGroup ℓ-zero) (k : Killed p (AbGroup→Group H)) where
      open WordIntervals.On g (commute d even) p H k
      open W.P using (degree)
      open C.R.R.H.C using (All)

      abstract
        blocks : (i : ℕ) → Factors p i → All (suc (degree i))
        blocks zero _ = first
        blocks (suc i) (h , w) = block i h (blocks i w)

        finish : Factors p j → All (9 + r)
        finish w = subst All (cong (λ q → n + suc q) (C.idx j) ∙ reorder g j n
          ∙ cong (λ q → 5 + (q + g)) (≡remainder+quotient d (4 + t)))
          (tail j n (fst b) (snd b) (blocks j w))
          where
          b : n ≤ 3 + g
          b = pred-≤-pred (mod< (3 + g) (4 + t))

  abstract
    test : Factors p j → A.Test
    test w H k = Block.finish H k w

    divides : Factors p j → Divides p E²
    divides w = A.transfer (test w)

    above : Factors p j → Free p (π'Gr (3 + r) S.X) → Free p (π'Gr (5 + r) S.W)
    above w = PrimaryVanishing.At.along p E² (divides w)

    next : Factors p j → Free p (π'Gr (3 + r) S.X) →
      Divisible p (π'Gr (4 + r) S.X) → Divisible p (π'Gr (6 + r) S.W)
    next w = WordDivision.At.lift g r p (test w)
