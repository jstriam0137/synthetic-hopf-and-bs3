{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsProfiles where

open import Cubical.Data.Bool.Base using (if_then_else_)
open import Cubical.Data.Nat.Base using (ℕ; _+_; _·_; _<ᵇ_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import SteenrodChains

-- Shifts are internal degrees t. The sphere appears at shift 0,
-- so an observation at layer s reads homotopy stem t − s.
-- A column i # (a ∷ b ∷ []) means Sqᵃ Sqᵇ of observation i.
radix : Word → ℕ
radix [] = 0
radix (a ∷ w) = a + 24 · radix w

code : Key → ℕ
code (i # w) = i + 12 · radix w

-- The resolution through internal degree 22 uses the initial columns
-- of the one through degree 32. Its contracting homotopy has its own
-- sparse table and the smaller radix used by code above.
import StableProfiles as Full

private
  prefix : ℕ → Profile → Profile
  prefix k P = profile k λ n → if n <ᵇ k then shift P n else 0

  rows : Profile → Rows → Rows
  rows P r n = if n <ᵇ count P then r n else []

P0 = Full.P0
R0 = Full.R0

P1 = prefix 5 Full.P1
R1 = rows P1 Full.R1

P2 = prefix 10 Full.P2
R2 = rows P2 Full.R2

P3 = prefix 10 Full.P3
R3 = rows P3 Full.R3

P4 = prefix 8 Full.P4
R4 = rows P4 Full.R4

P5 = prefix 7 Full.P5
R5 = rows P5 Full.R5

P6 = prefix 6 Full.P6
R6 = rows P6 Full.R6

P7 = prefix 3 Full.P7
R7 = rows P7 Full.R7

P8 = prefix 1 Full.P8
R8 = rows P8 Full.R8
