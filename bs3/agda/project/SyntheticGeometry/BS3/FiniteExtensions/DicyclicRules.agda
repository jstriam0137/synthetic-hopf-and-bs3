{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.FiniteExtensions.DicyclicRules where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.List using (List; []; _∷_; _++_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
import SyntheticGeometry.BS3.FiniteExtensions.GroupCalculus as Calc
import SyntheticGeometry.BS3.FiniteExtensions.PositivePresentation as P

repeat : ℕ → Bool → List Bool
repeat zero s = []
repeat (suc n) s = s ∷ repeat n s

module Rules {ℓ : Level} (G : Group ℓ) (x y : G .fst) (n m : ℕ)
  (length : n + n ≡ suc m)
  (half : Calc.Operations.power G x n ≡ GroupStr._·_ (G .snd) y y)
  (reverse : Calc.Operations.conjugate G y x ≡ GroupStr.inv (G .snd) x) where
  open Calc.Operations G
  generator : Bool → G .fst
  generator true = x
  generator false = y
  open P.Words G generator public

  run-repeat : (k : ℕ) (t : G .fst) → run (repeat k true) t ≡ power x k · t
  run-repeat zero t = sym (·IdL t)
  run-repeat (suc k) t = cong (x ·_) (run-repeat k t) ∙ ·Assoc x (power x k) t

  period : power x (suc m) ≡ 1g
  period = cong (power x) (sym length) ∙ Calc.DicyclicPeriod.period G x y n half reverse

  inverse-power : inv x ≡ power x m
  inverse-power = sym (invUniqueR period)

  slide-value : y · x ≡ power x m · y
  slide-value = sym (cancel-inverse-tail (y · x) y)
    ∙ cong (_· y) reverse ∙ cong (_· y) inverse-power

  period-rule : (t : G .fst) → run (repeat (suc m) true) t ≡ t
  period-rule t = run-repeat (suc m) t ∙ cong (_· t) period ∙ ·IdL t

  half-rule : (t : G .fst) → run (false ∷ false ∷ []) t ≡ run (repeat n true) t
  half-rule t = ·Assoc y y t ∙ cong (_· t) (sym half) ∙ sym (run-repeat n t)

  slide-rule : (t : G .fst)
    → run (false ∷ true ∷ []) t ≡ run (repeat m true ++ false ∷ []) t
  slide-rule t = ·Assoc y x t ∙ cong (_· t) slide-value
    ∙ sym (·Assoc (power x m) y t) ∙ sym (run-repeat m (y · t))
    ∙ append-repeat m t
    where
    append-repeat : (k : ℕ) (t : G .fst)
      → run (repeat k true) (y · t) ≡ run (repeat k true ++ false ∷ []) t
    append-repeat zero t = refl
    append-repeat (suc k) t = cong (x ·_) (append-repeat k t)
