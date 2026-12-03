{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorHeightMultiset where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ; +-zero; snotz; znots; injSuc)
import Cubical.Data.Vec as V
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.HITs.FreeComMonoids.Base as FCM
import Cubical.Data.Empty as Empty
import HopfInvariantOne.Algebra.MonomialMultiplicity as Count
import HopfInvariantOne.Algebra.MayMonomialWeight as May
import HopfInvariantOne.Algebra.ProjectiveMilnorMultiplicity as H
import HopfInvariantOne.Algebra.PolynomialMonomials as Poly
import HopfInvariantOne.Algebra.MilnorPolynomial as Milnor
open import Cubical.Algebra.CommRing
private
  module M = Count.Construction ℕ discreteℕ
  module W = May.Construction ℕ discreteℕ (λ _ → 0)
  module P = Poly.Construction ℕ
  module R = CommRingStr (Milnor.MilnorRing .snd)
  same-bit : ℕ → ℕ → ℕ
  same-bit zero zero = 1
  same-bit zero (suc h) = 0
  same-bit (suc j) zero = 0
  same-bit (suc j) (suc h) = same-bit j h
  selected : ∀ j → same-bit j j ≡ 1
  selected zero = refl
  selected (suc j) = selected j
  missed : ∀ i j → ¬ (i ≡ j) → same-bit i j ≡ 0
  missed zero zero ne = Empty.rec (ne refl)
  missed zero (suc j) ne = refl
  missed (suc i) zero ne = refl
  missed (suc i) (suc j) ne = missed i j (λ e → ne (cong suc e))
  indicator : ∀ i j → W.indicator i j ≡ same-bit i j
  indicator i j with discreteℕ i j
  ... | yes e = sym (cong (same-bit i) (sym e) ∙ selected i)
  ... | no ne = sym (missed i j ne)
  indexed : ℕ → M.Monomial
  indexed zero = FCM.ε
  indexed (suc h) = FCM.⟦ h ⟧
  shape : ∀ {n} → V.Vec ℕ n → M.Monomial
  shape V.[] = FCM.ε
  shape (h V.∷ hs) = indexed h FCM.· shape hs
  agrees : ∀ j h → same-bit j h ≡ H.copies j (suc h V.∷ V.[])
  agrees zero zero = refl
  agrees zero (suc h) = refl
  agrees (suc j) zero = refl
  agrees (suc j) (suc h) = agrees j h
  counted : ∀ {n} j (hs : V.Vec ℕ n) → M.multiplicity j (shape hs) ≡ H.copies j hs
  counted j V.[] = refl
  counted j (zero V.∷ hs) = counted j hs
  counted j (suc h V.∷ hs) = cong₂ _+_ (indicator j h ∙ agrees j h) (counted j hs)
    ∙ cong (_+ H.copies j hs) (+-zero _)

product : ∀ {n} → V.Vec ℕ n → Milnor.MilnorRing .fst
product V.[] = R.1r
product (h V.∷ hs) = Milnor.Single.ξ h R.· product hs
private
  named : ∀ h → P.monomial-value (indexed h) ≡ Milnor.Single.ξ h
  named zero = refl
  named (suc h) = refl
  realizes : ∀ {n} (hs : V.Vec ℕ n) → P.monomial-value (shape hs) ≡ product hs
  realizes V.[] = refl
  realizes (h V.∷ hs) = cong₂ R._·_ (named h) (realizes hs)

histogram : ∀ {m n} (xs : V.Vec ℕ m) (ys : V.Vec ℕ n) →
  (∀ j → H.copies j xs ≡ H.copies j ys) → product xs ≡ product ys
histogram xs ys same = sym (realizes xs) ∙ cong P.monomial-value (M.multiplicity-extensional (shape xs) (shape ys)
  (λ j → counted j xs ∙ same j ∙ sym (counted j ys))) ∙ realizes ys
