{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.DyadicValuation where

-- Uniqueness of the exact power-of-two factor with arbitrary odd
-- coefficient, and the valuation of a sum with unequal valuations.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.CubicFrobenius using () renaming (twoPower to P)
open import HopfInvariantOne.Algebra.BooleanReflection using (half; odd)
import HopfInvariantOne.Algebra.LucasParity as L
import HopfInvariantOne.Algebra.MayBinaryWeight as W
import HopfInvariantOne.Algebra.BinaryEdgeEndpoints as Endpoint

oddNat : ℕ → ℕ
oddNat c = suc (c + c)
dyadic : ℕ → ℕ → ℕ
dyadic c s = oddNat c · P s
private
  step : (c s : ℕ) → dyadic c (suc s) ≡ dyadic c s + dyadic c s
  step c s = sym (N.·-distribˡ (oddNat c) (P s) (P s))
  base : (c : ℕ) → dyadic c 0 ≡ oddNat c
  base c = N.·-identityʳ _
  cancel : (a b : ℕ) → a + a ≡ b + b → a ≡ b
  cancel a b equal = sym (L.half-double a) ∙ cong half (W.double-as-add a ∙ equal ∙ sym (W.double-as-add b)) ∙ L.half-double b
  no-even-odd : (a b : ℕ) → a + a ≡ oddNat b → ⊥
  no-even-odd a b equal = false≢true (sym (L.odd-double a) ∙ cong odd (W.double-as-add a ∙ equal ∙ cong suc (sym (W.double-as-add b))) ∙ L.odd-odd-double b)

unique : (c s e t : ℕ) → dyadic c s ≡ dyadic e t → (c ≡ e) × (s ≡ t)
unique c zero e zero equal = cancel c e (N.injSuc (sym (base c) ∙ equal ∙ base e)) , refl
unique c zero e (suc t) equal = Empty.rec (no-even-odd (dyadic e t) c (sym (step e t) ∙ sym equal ∙ base c))
unique c (suc s) e zero equal = Empty.rec (no-even-odd (dyadic c s) e (sym (step c s) ∙ equal ∙ base e))
unique c (suc s) e (suc t) equal = pair .fst , cong suc (pair .snd)
  where pair = unique c s e t (cancel (dyadic c s) (dyadic e t) (sym (step c s) ∙ equal ∙ step e t))

private
  combine : (c q a : ℕ) → oddNat c · a + ((q + q) · a) ≡ oddNat (c + q) · a
  combine c q a = solveℕ!
  factor : (e v s : ℕ) → dyadic e (suc v + s) ≡ (dyadic e v + dyadic e v) · P s
  factor e v s = cong (oddNat e ·_) (Endpoint.power-add (suc v) s)
    ∙ N.·-assoc (oddNat e) (P (suc v)) (P s) ∙ cong (_· P s) (step e v)

unequal-starts : (c s e t : ℕ) → s < t
  → Σ[ q ∈ ℕ ] dyadic c s + dyadic e t ≡ dyadic q s
unequal-starts c s e t (v , path) = c + dyadic e v ,
  (cong (dyadic c s +_) (cong (dyadic e) (sym path ∙ N.+-suc v s) ∙ factor e v s) ∙ combine c (dyadic e v) (P s))

lower-valuation : (c s e t q j : ℕ) → s < t
  → dyadic c s + dyadic e t ≡ dyadic q j → s ≡ j
lower-valuation c s e t q j strict equal = unique (sum .fst) s q j (sym (sum .snd) ∙ equal) .snd
  where sum = unequal-starts c s e t strict
