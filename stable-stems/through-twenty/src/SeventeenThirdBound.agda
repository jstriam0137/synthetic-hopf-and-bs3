{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenThirdBound where

-- The two divisibility tests now cancel inside π₂₀(S³).
open import Cubical.Data.Nat using (ℕ)
open import PrimaryVanishing using (Free)
open import StemSeven.TorsionTransfer using (Inverse)
import TenthCircleBounds
open TenthCircleBounds.Twenty using (G; cancel)
import SeventeenThirdPrimes as Third

abstract
  away : (p : ℕ) → Inverse p 2 → Inverse p 3 → Inverse p 5 → Free p G
  away p a b c = cancel p (Third.Away.divide p a b c)

  five : Free 5 G
  five = cancel 5 Third.five
