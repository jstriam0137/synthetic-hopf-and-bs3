{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductCornerWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Continuation.ProductShiftedGrid as Shift
import HopfInvariantOne.Continuation.ProductShiftedGridSquare as Squares

module At {ℓ : Level} (grid : Stair.Grid ℓ) where
  private
    module R = Shift.At grid
    module P = Squares.Compatibility grid
  C : ℕ → Pointed ℓ
  C n = R.S.Stair n 0 0
  d : (n : ℕ) → C (suc n) →∙ C n
  d n = R.V.step n 0 0
  corner : (n : ℕ) → R.T.Stair n 1 0 →∙ C (suc (suc n))
  corner n = R.S.tail (suc n) 0 0 ∘∙ R.insert n 1 0
  corner-square : (n : ℕ) → d (suc (suc n)) ∘∙ corner (suc n) ≡ corner n ∘∙ R.W.step n 1 0
  corner-square n =
    sym (∘∙-assoc (d (suc (suc n))) (R.S.tail (suc (suc n)) 0 0) (R.insert (suc n) 1 0))
    ∙ cong (_∘∙ R.insert (suc n) 1 0) (R.V.step-tail (suc n) 0 0)
    ∙ ∘∙-assoc (R.S.tail (suc n) 0 0) (R.V.step (suc n) 1 0) (R.insert (suc n) 1 0)
    ∙ cong (R.S.tail (suc n) 0 0 ∘∙_) (P.natural n 1 0)
    ∙ sym (∘∙-assoc (R.S.tail (suc n) 0 0) (R.insert n 1 0) (R.W.step n 1 0))
  prior = d 1 ∘∙ corner 0
  local : TowerSix ℓ
  local = record { X₀ = C 1 ; X₁ = R.T.Stair 0 1 0 ; X₂ = R.T.Stair 1 1 0 ; X₃ = R.T.Stair 2 1 0 ;
    X₄ = R.T.Stair 3 1 0 ; X₅ = R.T.Stair 4 1 0 ;
    i₀ = prior ; i₁ = R.W.step 0 1 0 ; i₂ = R.W.step 1 1 0 ; i₃ = R.W.step 2 1 0 ; i₄ = R.W.step 3 1 0 }
  global-late : TowerSix ℓ
  global-late = record { X₀ = C 1 ; X₁ = C 2 ; X₂ = C 3 ; X₃ = C 4 ; X₄ = C 5 ; X₅ = C 6 ;
    i₀ = d 1 ; i₁ = d 2 ; i₂ = d 3 ; i₃ = d 4 ; i₄ = d 5 }
  window : TowerSixMap local global-late
  window = record { on₀ = idfun∙ (C 1) ; on₁ = corner 0 ; on₂ = corner 1 ; on₃ = corner 2 ;
    on₄ = corner 3 ; on₅ = corner 4 ; square₀ = sym (∘∙-idʳ prior) ;
    square₁ = corner-square 0 ; square₂ = corner-square 1 ; square₃ = corner-square 2 ; square₄ = corner-square 3 }
