{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.SquarefreeMonomialProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
import Cubical.HITs.FreeComMonoids.Base as FCM
open import HopfInvariantOne.Algebra.ExteriorSquarefreeBasis using (Mask)

module At (V : Type₀) where
  Monomial = FCM.FreeComMonoid V
  product : ∀ {l} → Mask l → (F.Fin l → Monomial) → Monomial
  product {zero} tt f = FCM.ε
  product {suc l} (false , m) f = product m (λ j → f (F.suc j))
  product {suc l} (true , m) f = f F.zero FCM.· product m (λ j → f (F.suc j))
