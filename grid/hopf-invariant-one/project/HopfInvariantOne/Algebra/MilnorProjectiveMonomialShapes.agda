{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorProjectiveMonomialShapes where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ; +-zero; znots; snotz; injSuc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.FinData.Base using (Fin)
import Cubical.Data.Vec as V
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.FreeComMonoids.Base as FC
open import Cubical.Algebra.CommRing
import HopfInvariantOne.Algebra.MilnorSlotExponentPresentation as Present
import HopfInvariantOne.Algebra.ProjectiveMilnorMultiplicity as Count
import HopfInvariantOne.Algebra.TrimmedMilnorDigits as Digits
import HopfInvariantOne.Algebra.MayTensorWeight as May
import HopfInvariantOne.Algebra.MilnorPolynomial as Milnor
import HopfInvariantOne.Algebra.PolynomialMonomials as Poly

module At (n : ℕ) where
  module P = Present.At n
  module B = Poly.Construction P.W.Variable
  module R = CommRingStr (Milnor.TensorRing (Fin n) .snd)
  ξ = Milnor.Slots.ξ (Fin n)
  private
    equal : ℕ → ℕ → ℕ
    equal zero zero = 1
    equal zero (suc j) = 0
    equal (suc j) zero = 0
    equal (suc i) (suc j) = equal i j
    diagonal : ∀ j → equal j j ≡ 1
    diagonal zero = refl
    diagonal (suc j) = diagonal j
    away : ∀ i j → ¬ (i ≡ j) → equal i j ≡ 0
    away zero zero ne = Empty.rec (ne refl)
    away zero (suc j) ne = refl
    away (suc i) zero ne = refl
    away (suc i) (suc j) ne = away i j (λ eq → ne (cong suc eq))
    singleton : ∀ j h → equal j h ≡ Count.copies j (suc h V.∷ V.[])
    singleton zero zero = refl
    singleton zero (suc h) = refl
    singleton (suc j) zero = refl
    singleton (suc j) (suc h) = singleton j h
    counted-step : ∀ {p} j h (xs : V.Vec ℕ p) → equal j h +ℕ Count.copies j xs ≡ Count.copies j (suc h V.∷ xs)
    counted-step j h xs = cong (_+ℕ Count.copies j xs) (singleton j h ∙ +-zero _)
    indicator : ∀ s j h → P.M.indicator (s , j) (s , h) ≡ equal j h
    indicator s j h with discreteℕ j h
    ... | yes e = cong (P.M.indicator (s , j)) (cong (s ,_) (sym e)) ∙ P.M.indicator-self (s , j)
      ∙ sym (cong (equal j) (sym e) ∙ diagonal j)
    ... | no ne = P.M.indicator-other (s , j) (s , h) (λ eq → ne (cong snd eq)) ∙ sym (away j h ne)
  shape : ∀ {p} → Fin n → V.Vec ℕ p → P.M.Monomial
  shape s V.[] = FC.ε
  shape s (zero V.∷ xs) = shape s xs
  shape s (suc h V.∷ xs) = FC.⟦ s , h ⟧ FC.· shape s xs
  private
    on : ∀ {p} s j (xs : V.Vec ℕ p) → P.M.multiplicity (s , j) (shape s xs) ≡ Count.copies j xs
    on s j V.[] = refl
    on s j (zero V.∷ xs) = on s j xs
    on s j (suc h V.∷ xs) = cong₂ _+ℕ_ (indicator s j h) (on s j xs) ∙ counted-step j h xs
    off : ∀ {p} s t j (xs : V.Vec ℕ p) → ¬ (s ≡ t) → P.M.multiplicity (s , j) (shape t xs) ≡ 0
    off s t j V.[] ne = refl
    off s t j (zero V.∷ xs) ne = off s t j xs ne
    off s t j (suc h V.∷ xs) ne = cong₂ _+ℕ_ (P.M.indicator-other (s , j) (t , h) (λ e → ne (cong fst e))) (off s t j xs ne)

  keys : (sizes : Fin n → ℕ) → ((s : Fin n) → V.Vec ℕ (sizes s)) → P.M.Monomial
  keys sizes v = P.P.productFin n (λ s → shape s (v s))
  reconstruct : ∀ sizes v (rows : P.DigitsBySlot)
    → ((s : Fin n) (j : ℕ) → Count.copies j (v s) ≡ Digits.at (rows s) j)
    → P.encode rows ≡ keys sizes v
  reconstruct sizes v rows h = P.Equality.multiplicity-extensional _ _ λ { (s , j) → P.counts rows s j ∙ sym (h s j)
    ∙ sym (P.P.multiplicity-productFin (s , j) n _ ∙ May.sumFin-single n s (Count.copies j (v s)) _ (on s j (v s)) (λ t ne → off s t j (v t) (λ e → ne (sym e)))) }

  product : ∀ {p} → Fin n → V.Vec ℕ p → Milnor.TensorRing (Fin n) .fst
  product s V.[] = R.1r
  product s (h V.∷ hs) = ξ s h R.· product s hs
  represents : ∀ {p} s (hs : V.Vec ℕ p) → B.monomial-value (shape s hs) ≡ product s hs
  represents s V.[] = refl
  represents s (zero V.∷ hs) = represents s hs ∙ sym (R.·IdL _)
  represents s (suc h V.∷ hs) = cong (ξ s (suc h) R.·_) (represents s hs)
