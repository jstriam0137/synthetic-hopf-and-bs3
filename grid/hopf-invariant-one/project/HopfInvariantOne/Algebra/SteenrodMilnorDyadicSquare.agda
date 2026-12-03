{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SteenrodMilnorDyadicSquare where

-- Instability, Cartan, and Lucas parity completely determine the actual
-- action of an individual square on any dyadic projective power.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Order as O
open O using (_<_)
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import HopfInvariantOne.Algebra.BooleanReflection using (choose₂)
open import HopfInvariantOne.Algebra.BinomialParity using (choose₂-zero-right)
open import HopfInvariantOne.Algebra.BinomialSymmetry using (choose₂-diagonal)
open import HopfInvariantOne.Algebra.AdemBinomial using (choose₂-power-periodic)
open import HopfInvariantOne.SteenrodSource.SecondTermLaws using (choose₂-above-zero)
open import HopfInvariantOne.Algebra.MilnorProjection using (twoPower)
import HopfInvariantOne.Algebra.MilnorInternalGrading as M
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as S
open import HopfInvariantOne.Algebra.SteenrodMilnorProjectivePowers using (square-on-power)

active-index : (k a : ℕ) → 0 < a → choose₂ (twoPower k) a ≡ true → a ≡ twoPower k
active-index k zero positive h = Empty.rec (O.¬-<-zero positive)
active-index k (suc a) positive h with O._≟_ (suc a) (twoPower k)
... | O.eq e = e
... | O.gt large = Empty.rec (false≢true (sym (choose₂-above-zero (twoPower k) (suc a) large) ∙ h))
... | O.lt small = Empty.rec (false≢true (sym below ∙ h))
  where
  below : choose₂ (twoPower k) (suc a) ≡ false
  below = cong (λ z → choose₂ z (suc a)) (M.twoPower-standard k) ∙ choose₂-power-periodic k 0 (suc a)
    (<→<ᵗ (subst (suc a <_) (M.twoPower-standard k) small))


doubles : (k : ℕ) → S.C.SqH⁺ (twoPower k) (twoPower k) (S.gen (twoPower k)) ≡ S.gen (twoPower (suc k))
doubles k = square-on-power (twoPower k) (twoPower k) ∙ cong (S.bit _) (choose₂-diagonal (twoPower k))

fixed : (k : ℕ) → S.C.SqH⁺ (twoPower k) 0 (S.gen (twoPower k)) ≡ S.gen (twoPower k + 0)
fixed k = square-on-power (twoPower k) 0 ∙ cong (S.bit _) (choose₂-zero-right (twoPower k))

vanishes : (k a : ℕ) → 0 < a → (a ≡ twoPower k → ⊥) →
  S.C.SqH⁺ (twoPower k) a (S.gen (twoPower k)) ≡ S.bit (twoPower k + a) false
vanishes k a pos other = square-on-power (twoPower k) a ∙ cong (S.bit _) (off (choose₂ (twoPower k) a) refl)
  where
  off : (b : Bool) → choose₂ (twoPower k) a ≡ b → b ≡ false
  off false h = refl
  off true h = Empty.rec (other (active-index k a pos h))
