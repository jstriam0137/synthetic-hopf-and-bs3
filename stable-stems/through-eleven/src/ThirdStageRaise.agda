{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdStageRaise where

-- Compare all three placements of the degree map under double
-- suspension from the seven-sphere to the nine-sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π')
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import HigherStems.HopfPrimary using (module Three)
open import SuspensionComposition using (iterate)
open import SuspendedClasses using (normalize)
open import BetaOne as B using (α₁)
open import TodaPairRaise using (module Twice)
import HigherStems.Toda as Toda

abstract
  step : (k : ℕ) → ∣ suspFun∙ (fst (α₁ k)) ∣₂ ≡ ∣ α₁ (suc k) ∣₂
  step k = cong ∣_∣₂ (normalize (Three.index k) (α₁ k)) ∙ B.step k

private
  d : (n : ℕ) → ∣ suspFun∙ (fst (degree n 3)) ∣₂ ≡ ∣ degree (suc n) 3 ∣₂
  d n = ordinary-degree-class n 3
  E = iterate 13 6 2

module L = Toda.Bracket (degree 6 3) (α₁ 2) (α₁ 5)
module L' = Toda.Bracket (degree 8 3) (α₁ 4) (α₁ 7)
module M = Toda.Bracket (α₁ 2) (degree 9 3) (α₁ 5)
module M' = Toda.Bracket (α₁ 4) (degree 11 3) (α₁ 7)
module R = Toda.Bracket (α₁ 2) (α₁ 5) (degree 12 3)
module R' = Toda.Bracket (α₁ 4) (α₁ 7) (degree 14 3)

abstract
  left : (x : π' 14 (S₊∙ 7)) → L.Member x → L'.Member (fst E x)
  left = Twice.send (degree 6 3) (α₁ 2) (α₁ 5)
    (degree 7 3) (α₁ 3) (α₁ 6) (degree 8 3) (α₁ 4) (α₁ 7)
    (d 6) (step 2) (step 5) (d 7) (step 3) (step 6)

  middle : (x : π' 14 (S₊∙ 7)) → M.Member x → M'.Member (fst E x)
  middle = Twice.send (α₁ 2) (degree 9 3) (α₁ 5)
    (α₁ 3) (degree 10 3) (α₁ 6) (α₁ 4) (degree 11 3) (α₁ 7)
    (step 2) (d 9) (step 5) (step 3) (d 10) (step 6)

  right : (x : π' 14 (S₊∙ 7)) → R.Member x → R'.Member (fst E x)
  right = Twice.send (α₁ 2) (α₁ 5) (degree 12 3)
    (α₁ 3) (α₁ 6) (degree 13 3) (α₁ 4) (α₁ 7) (degree 14 3)
    (step 2) (step 5) (d 12) (step 3) (step 6) (d 13)
