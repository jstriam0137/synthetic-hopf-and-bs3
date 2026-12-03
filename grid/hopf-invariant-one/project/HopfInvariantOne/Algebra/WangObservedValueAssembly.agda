{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.WangObservedValueAssembly where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-sucℕ; zero-≤; ≤-refl)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.WangBoundedValues as Wang
import HopfInvariantOne.Algebra.WangValueObservation as Obs

module Laws (T P : ℕ → AbGroup ℓ-zero) (named : (a : ℕ) → T a .fst)
  (left : (a : ℕ) → AbGroupHom (T a) (P a)) (right : (a : ℕ) → AbGroupHom (T (suc a)) (P a))
  (last : ℕ) (v : (a : ℕ) → a ≤ last → T a .fst) where
  Base : Type₀
  Base = v 0 zero-≤ ≡ named 0
  Products : Type₀
  Products = (a : ℕ) (h : suc a ≤ last) → AbGroupStr.0g (P a .snd) ≡
    AbGroupStr._+_ (P a .snd) (left a .fst (v a (≤-trans ≤-sucℕ h))) (right a .fst (v (suc a) h))

module At (last : ℕ) (values : Wang.At.Values last) where
  open Laws Wang.O.Target Wang.O.PairTarget Wang.O.expected Wang.O.left Wang.O.right last values public
  private module W = Wang.At last using (Data)
  steps : Base → Products → W.Data
  W.Data.value (steps base products) = values
  W.Data.base (steps base products) = base
  W.Data.products (steps base products) = products
  module On (G : AbGroup ℓ-zero) (x : G .fst) (ρ : AbGroupHom G (Wang.O.Target last))
    (computes : ρ .fst x ≡ values last ≤-refl) where
    private module V = Obs.At last G x using (Reading)
    reading : Base → Products → V.Reading
    V.Reading.steps (reading base products) = steps base products
    V.Reading.observe (reading base products) = ρ
    V.Reading.computes (reading base products) = computes
