{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirdSphereExponent where

-- A finite initial segment of the circle filtration gives a positive
-- exponent for each higher homotopy group of S³.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Homotopy.Connected using (isConnectedFun≤)
import Cubical.HITs.PropositionalTruncation as T
import CircleFiltration
import CircleBounds

module At (n : ℕ) where
  open CircleBounds.At n using (module D; Finite; factor)
  private
    module F = CircleFiltration.On (λ _ → D.Stage) (D.start 2 1)
      (λ r → D.next (2 + r · 2) (2 + r)) using (cover)

  abstract
    exponent : T.∥ Finite ∥₁
    exponent = T.map (λ { (X , i , c , h) →
      factor i (isConnectedFun≤ (4 + n) (5 + n · 2) i (suc n , solveℕ!) c) h })
      (F.cover n)
