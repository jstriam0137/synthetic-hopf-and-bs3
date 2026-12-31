{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RhoCertificates where

import StableProfiles

-- Finite resolutions for the relative filtration and the projecting sphere.

module Relative where
  open import Cubical.Data.Bool.Base using (Bool; true; if_then_else_)
  open import Cubical.Data.Nat.Base using (ℕ; _+_; _·_; _≡ᵇ_; _<ᵇ_)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import SteenrodChains

  -- Shifts are internal degrees t. The sphere appears at shift 0,
  -- so an observation at layer s reads homotopy stem t − s.
  -- A column i # (a ∷ b ∷ []) means Sqᵃ Sqᵇ of observation i.
  radix : Word → ℕ
  radix [] = 0
  radix (a ∷ w) = a + 21 · radix w

  code : Key → ℕ
  code (i # w) = i + 24 · radix w

  P0 : Profile
  P0 = StableProfiles.P0

  R0 : Rows
  R0 _ = []

  P1 : Profile
  P1 = profile 5 λ n → if n ≡ᵇ 0 then 1 else if n ≡ᵇ 1 then 2 else if n ≡ᵇ 2 then 4 else if n ≡ᵇ 3 then 12 else if n ≡ᵇ 4 then 16 else 0

  R1 : Rows
  R1 0 = 0 # (1 ∷ []) ∷ []
  R1 1 = 0 # (2 ∷ []) ∷ []
  R1 2 = 0 # (4 ∷ []) ∷ []
  R1 3 = 0 # (12 ∷ []) ∷ []
  R1 4 = 0 # (16 ∷ []) ∷ []
  R1 _ = []

  P2 : Profile
  P2 = profile 9 λ n → if n ≡ᵇ 0 then 2 else if n ≡ᵇ 1 then 4 else if n ≡ᵇ 2 then 5 else if n ≡ᵇ 3 then 8 else if n ≡ᵇ 4 then 13 else if n ≡ᵇ 5 then 16 else if n ≡ᵇ 6 then 17 else if n ≡ᵇ 7 then 18 else if n ≡ᵇ 8 then 18 else 0

  R2 : Rows
  R2 0 = 0 # (1 ∷ []) ∷ []
  R2 1 = 1 # (2 ∷ []) ∷ 0 # (3 ∷ []) ∷ []
  R2 2 = 2 # (1 ∷ []) ∷ 1 # (2 ∷ 1 ∷ []) ∷ 0 # (4 ∷ []) ∷ []
  R2 3 = 2 # (4 ∷ []) ∷ 1 # (6 ∷ []) ∷ 0 # (7 ∷ []) ∷ []
  R2 4 = 3 # (1 ∷ []) ∷ 2 # (6 ∷ 3 ∷ []) ∷ 1 # (10 ∷ 1 ∷ []) ∷ 0 # (12 ∷ []) ∷ []
  R2 5 = 3 # (4 ∷ []) ∷ 1 # (14 ∷ []) ∷ 0 # (15 ∷ []) ∷ []
  R2 6 = 4 # (1 ∷ []) ∷ 1 # (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 3 ∷ []) ∷ 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ 0 # (14 ∷ 2 ∷ []) ∷ 1 # (15 ∷ []) ∷ 0 # (16 ∷ []) ∷ []
  R2 7 = 3 # (4 ∷ 2 ∷ []) ∷ 2 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 2 # (14 ∷ []) ∷ 0 # (14 ∷ 3 ∷ []) ∷ []
  R2 8 = 4 # (2 ∷ []) ∷ 2 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 2 # (14 ∷ []) ∷ 0 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 1 # (16 ∷ []) ∷ []
  R2 _ = []

  P3 : Profile
  P3 = profile 7 λ n → if n ≡ᵇ 0 then 3 else if n ≡ᵇ 1 then 6 else if n ≡ᵇ 2 then 11 else if n ≡ᵇ 3 then 14 else if n ≡ᵇ 4 then 18 else if n ≡ᵇ 5 then 18 else if n ≡ᵇ 6 then 19 else 0

  R3 : Rows
  R3 0 = 0 # (1 ∷ []) ∷ []
  R3 1 = 2 # (1 ∷ []) ∷ 1 # (2 ∷ []) ∷ 0 # (4 ∷ []) ∷ []
  R3 2 = 3 # (2 ∷ 1 ∷ []) ∷ 1 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (6 ∷ []) ∷ 1 # (7 ∷ []) ∷ []
  R3 3 = 4 # (1 ∷ []) ∷ 3 # (6 ∷ []) ∷ 1 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (12 ∷ []) ∷ []
  R3 4 = 6 # (1 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 1 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (12 ∷ 4 ∷ []) ∷ 2 # (13 ∷ []) ∷ 0 # (14 ∷ 2 ∷ []) ∷ 0 # (16 ∷ []) ∷ []
  R3 5 = 4 # (4 ∷ 1 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 1 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (12 ∷ 4 ∷ []) ∷ 2 # (13 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ 0 # (14 ∷ 2 ∷ []) ∷ []
  R3 6 = 5 # (2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ []) ∷ 1 # (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 4 ∷ []) ∷ 1 # (11 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (12 ∷ 5 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 1 # (15 ∷ []) ∷ []
  R3 _ = []

  P4 : Profile
  P4 = profile 6 λ n → if n ≡ᵇ 0 then 4 else if n ≡ᵇ 1 then 12 else if n ≡ᵇ 2 then 13 else if n ≡ᵇ 3 then 18 else if n ≡ᵇ 4 then 19 else if n ≡ᵇ 5 then 19 else 0

  R4 : Rows
  R4 0 = 0 # (1 ∷ []) ∷ []
  R4 1 = 1 # (5 ∷ 1 ∷ []) ∷ 0 # (9 ∷ []) ∷ []
  R4 2 = 2 # (2 ∷ []) ∷ 1 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (7 ∷ []) ∷ 0 # (8 ∷ 2 ∷ []) ∷ 0 # (10 ∷ []) ∷ []
  R4 3 = 3 # (3 ∷ 1 ∷ []) ∷ 2 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (7 ∷ []) ∷ 1 # (8 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (10 ∷ 2 ∷ []) ∷ 0 # (10 ∷ 5 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ 0 # (15 ∷ []) ∷ []
  R4 4 = 4 # (1 ∷ []) ∷ 1 # (8 ∷ 4 ∷ 1 ∷ []) ∷ 0 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ 0 # (14 ∷ 2 ∷ []) ∷ 0 # (16 ∷ []) ∷ []
  R4 5 = 5 # (1 ∷ []) ∷ 3 # (4 ∷ 1 ∷ []) ∷ 3 # (5 ∷ []) ∷ 1 # (8 ∷ 4 ∷ 1 ∷ []) ∷ 0 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ 0 # (14 ∷ 2 ∷ []) ∷ []
  R4 _ = []

module RelativeCheck where
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Bool.Base using (Bool; true; if_then_else_)
  open import Cubical.Data.Nat.Base using (ℕ; _+_; _·_; _≡ᵇ_; _<ᵇ_)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import SteenrodChains
  open Relative

  -- Sparse values of h on the admissible basis, indexed by generator
  -- and base-21 word code. Omitted entries are zero. The final tests
  -- check d² = 0 on generators and dh + hd = 1 on the augmented kernel.

  private
    table0 : ℕ → Chain
    table0 n =
      if n <ᵇ 2280 then
        if n <ᵇ 864 then
          if n <ᵇ 408 then
            if n <ᵇ 216 then
              if n <ᵇ 96 then
                if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
                if n ≡ᵇ 48 then 1 # ([]) ∷ [] else
                if n ≡ᵇ 72 then 1 # (1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 96 then 2 # ([]) ∷ [] else
                if n ≡ᵇ 120 then 2 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 144 then 2 # (2 ∷ []) ∷ 0 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 168 then 2 # (3 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 312 then
                if n ≡ᵇ 216 then 2 # (4 ∷ 1 ∷ []) ∷ 2 # (5 ∷ []) ∷ 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 240 then 2 # (4 ∷ 2 ∷ []) ∷ 0 # (7 ∷ 2 ∷ []) ∷ 1 # (8 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 264 then 2 # (5 ∷ 2 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 288 then 3 # ([]) ∷ [] else
                []
              else
                if n ≡ᵇ 312 then 3 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 336 then 3 # (2 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 360 then 3 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 384 then 4 # ([]) ∷ [] else
                []
          else
            if n <ᵇ 672 then
              if n <ᵇ 576 then
                if n ≡ᵇ 408 then 4 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 432 then 4 # (2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 456 then 4 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 552 then 0 # (2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 576 then 1 # (2 ∷ []) ∷ [] else
                if n ≡ᵇ 600 then 0 # (4 ∷ []) ∷ [] else
                if n ≡ᵇ 624 then 0 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 648 then 0 # (6 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 768 then
                if n ≡ᵇ 672 then 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 696 then 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 720 then 0 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 744 then 0 # (10 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 768 then 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 792 then 0 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 816 then 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 840 then 0 # (14 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 1392 then
            if n <ᵇ 1200 then
              if n <ᵇ 1104 then
                if n ≡ᵇ 864 then 0 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 888 then 0 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 912 then 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 936 then 0 # (18 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1104 then 1 # (4 ∷ []) ∷ [] else
                if n ≡ᵇ 1128 then 1 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 1152 then 1 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 1176 then 2 # (5 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1296 then
                if n ≡ᵇ 1200 then 1 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 1224 then 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 1248 then 1 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 1272 then 1 # (11 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1296 then 1 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 1320 then 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 1344 then 1 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 1368 then 3 # (5 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 1800 then
              if n <ᵇ 1704 then
                if n ≡ᵇ 1392 then 1 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 1416 then 1 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 1656 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1680 then 2 # (6 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1704 then 1 # (8 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1728 then 2 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1752 then 1 # (10 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1776 then 1 # (11 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1896 then
                if n ≡ᵇ 1800 then 1 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1824 then 2 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1848 then 1 # (14 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1872 then 3 # (6 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1896 then 1 # (16 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2208 then 2 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 2232 then 2 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 2256 then 2 # (10 ∷ []) ∷ [] else
                []
      else
        if n <ᵇ 12384 then
          if n <ᵇ 11760 then
            if n <ᵇ 2808 then
              if n <ᵇ 2352 then
                if n ≡ᵇ 2280 then 2 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 2304 then 2 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 2328 then 2 # (13 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 2352 then 2 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 2376 then 2 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 2760 then 2 # (10 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2784 then 2 # (11 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 3336 then
                if n ≡ᵇ 2808 then 2 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2832 then 2 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 2856 then 2 # (14 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 3312 then 2 # (12 ∷ 2 ∷ []) ∷ 0 # (12 ∷ 5 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 3336 then 2 # (12 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 11688 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11712 then 1 # (4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11736 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 11952 then
              if n <ᵇ 11856 then
                if n ≡ᵇ 11760 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11784 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11808 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11832 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 11856 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11880 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11904 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11928 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 12288 then
                if n ≡ᵇ 11952 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11976 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12240 then 1 # (6 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12264 then 1 # (7 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 12288 then 1 # (8 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12312 then 1 # (9 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12336 then 1 # (10 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12360 then 1 # (11 ∷ 2 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 23376 then
            if n <ᵇ 12888 then
              if n <ᵇ 12792 then
                if n ≡ᵇ 12384 then 1 # (12 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12408 then 1 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12432 then 1 # (14 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12456 then 1 # (15 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 12792 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12816 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12840 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12864 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 13368 then
                if n ≡ᵇ 12888 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12912 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12936 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 13344 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 13368 then 2 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 13392 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 13416 then 2 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 13896 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 23976 then
              if n <ᵇ 23472 then
                if n ≡ᵇ 23376 then 1 # (8 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 23400 then 1 # (9 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 23424 then 1 # (10 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 23448 then 1 # (11 ∷ 4 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 23472 then 1 # (12 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 23496 then 1 # (13 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 23928 then 1 # (10 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 23952 then 1 # (11 ∷ 5 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 245712 then
                if n ≡ᵇ 23976 then 1 # (12 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 245640 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 245664 then 1 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 245688 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 245712 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 245736 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 246192 then 1 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 246216 then 1 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                []

  h0 : Matrix
  h0 k = table0 (code k)

  private
    table1 : ℕ → Chain
    table1 n =
      if n <ᵇ 11691 then
        if n <ᵇ 888 then
          if n <ᵇ 625 then
            if n <ᵇ 554 then
              if n <ᵇ 169 then
                if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
                if n ≡ᵇ 72 then 1 # ([]) ∷ [] else
                if n ≡ᵇ 73 then 1 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 98 then 3 # ([]) ∷ [] else
                if n ≡ᵇ 99 then 5 # ([]) ∷ [] else
                []
              else
                if n ≡ᵇ 169 then 3 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 170 then 3 # (3 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 171 then 5 # (3 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 361 then 5 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 552 then 0 # (2 ∷ []) ∷ [] else
                if n ≡ᵇ 553 then 2 # ([]) ∷ [] else
                []
            else
              if n <ᵇ 578 then
                if n ≡ᵇ 554 then 2 # (2 ∷ []) ∷ 1 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 555 then 4 # (2 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 556 then 6 # (2 ∷ []) ∷ 5 # (2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 576 then 0 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 577 then 2 # (1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 578 then 2 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 579 then 4 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 600 then 0 # (4 ∷ []) ∷ [] else
                if n ≡ᵇ 601 then 1 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 603 then 6 # ([]) ∷ 5 # (1 ∷ []) ∷ 4 # (4 ∷ []) ∷ 2 # (8 ∷ 4 ∷ []) ∷ 3 # (9 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 624 then 1 # (3 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 721 then
              if n <ᵇ 651 then
                if n ≡ᵇ 625 then 1 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 626 then 2 # (4 ∷ 1 ∷ []) ∷ 2 # (5 ∷ []) ∷ 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 627 then 6 # (1 ∷ []) ∷ 4 # (5 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 648 then 0 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 650 then 3 # (2 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 651 then 5 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 672 then 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 673 then 3 # (2 ∷ []) ∷ 2 # (4 ∷ 1 ∷ []) ∷ 2 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 696 then 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 698 then 3 # (4 ∷ 1 ∷ []) ∷ 3 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 720 then 0 # (9 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 816 then
                if n ≡ᵇ 721 then 3 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 722 then 3 # (5 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 744 then 0 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 768 then 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 792 then 0 # (12 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 816 then 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 817 then 4 # (2 ∷ 1 ∷ []) ∷ 0 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 818 then 3 # (7 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 840 then 0 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 864 then 0 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 865 then 6 # (1 ∷ []) ∷ 5 # (2 ∷ []) ∷ 4 # (5 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ 0 # (16 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 1729 then
            if n <ᵇ 1322 then
              if n <ᵇ 1131 then
                if n ≡ᵇ 888 then 0 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 912 then 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 1107 then 7 # ([]) ∷ 8 # ([]) ∷ [] else
                if n ≡ᵇ 1128 then 1 # (4 ∷ []) ∷ [] else
                if n ≡ᵇ 1129 then 1 # (5 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1131 then 7 # (1 ∷ []) ∷ 8 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 1154 then 3 # (4 ∷ []) ∷ [] else
                if n ≡ᵇ 1178 then 3 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 1202 then 3 # (4 ∷ 2 ∷ []) ∷ 3 # (5 ∷ 1 ∷ []) ∷ 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (7 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ 2 # (8 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1226 then 3 # (5 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1250 then 4 # (2 ∷ 1 ∷ []) ∷ 3 # (6 ∷ 2 ∷ []) ∷ 2 # (8 ∷ 3 ∷ []) ∷ 2 # (9 ∷ 2 ∷ []) ∷ 2 # (10 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ 0 # (14 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1681 then
                if n ≡ᵇ 1322 then 3 # (8 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 1656 then 1 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 1657 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1658 then 4 # ([]) ∷ [] else
                if n ≡ᵇ 1680 then 1 # (7 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1681 then 1 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1682 then 4 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 1704 then 1 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 1705 then 1 # (8 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1706 then 3 # (5 ∷ 2 ∷ []) ∷ 3 # (6 ∷ 1 ∷ []) ∷ 1 # (10 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1728 then 1 # (9 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 1849 then
              if n <ᵇ 1777 then
                if n ≡ᵇ 1729 then 1 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1752 then 1 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 1753 then 1 # (10 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1754 then 3 # (6 ∷ 3 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1776 then 1 # (11 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1777 then 1 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1800 then 1 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 1801 then 1 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1824 then 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 1825 then 3 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1848 then 1 # (14 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 2762 then
                if n ≡ᵇ 1849 then 1 # (14 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1872 then 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 2210 then 3 # (8 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 2234 then 3 # (9 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 2258 then 3 # (10 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 2762 then 3 # (10 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2784 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2832 then 3 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 11688 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11689 then 2 # (4 ∷ []) ∷ 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 11690 then 2 # (4 ∷ 2 ∷ []) ∷ 0 # (7 ∷ 2 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                []
      else
        if n <ᵇ 12338 then
          if n <ᵇ 11880 then
            if n <ᵇ 11785 then
              if n <ᵇ 11737 then
                if n ≡ᵇ 11691 then 4 # (4 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 11712 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11713 then 2 # (4 ∷ 1 ∷ []) ∷ 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 11714 then 2 # (5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11736 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 11737 then 3 # (2 ∷ 1 ∷ []) ∷ 2 # (6 ∷ []) ∷ 1 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 11738 then 2 # (6 ∷ 2 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 1 # (9 ∷ []) ∷ 0 # (9 ∷ 2 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 11760 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11761 then 2 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 11762 then 2 # (7 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 11784 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 11832 then
                if n ≡ᵇ 11785 then 3 # (4 ∷ 1 ∷ []) ∷ 3 # (5 ∷ []) ∷ 2 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 11786 then 2 # (8 ∷ 2 ∷ []) ∷ 1 # (8 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 11808 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11809 then 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (8 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 11810 then 2 # (9 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 11832 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11833 then 2 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 11834 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 2 # (10 ∷ 2 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 11856 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11857 then 2 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 11858 then 2 # (11 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 12264 then
              if n <ᵇ 11928 then
                if n ≡ᵇ 11880 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11881 then 2 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 11882 then 2 # (12 ∷ 2 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 11904 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11905 then 3 # (7 ∷ 3 ∷ []) ∷ 2 # (13 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 11928 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11929 then 2 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 11952 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12240 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12241 then 2 # (6 ∷ 1 ∷ []) ∷ 1 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 12242 then 2 # (6 ∷ 3 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (12 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 12290 then
                if n ≡ᵇ 12264 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12265 then 2 # (7 ∷ 1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 12266 then 2 # (7 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 12288 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12289 then 2 # (8 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 12290 then 2 # (8 ∷ 3 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 12312 then 1 # (7 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12313 then 2 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 12314 then 2 # (9 ∷ 3 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 12336 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12337 then 2 # (10 ∷ 1 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 12912 then
            if n <ᵇ 12794 then
              if n <ᵇ 12385 then
                if n ≡ᵇ 12338 then 2 # (10 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12360 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12361 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12362 then 3 # (11 ∷ []) ∷ 2 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12384 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 12385 then 2 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 12408 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12409 then 3 # (11 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 12432 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12792 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12793 then 1 # (8 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 12841 then
                if n ≡ᵇ 12794 then 6 # ([]) ∷ 5 # (1 ∷ []) ∷ 3 # (6 ∷ 3 ∷ []) ∷ 2 # (8 ∷ 4 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 12816 then 1 # (8 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12817 then 1 # (8 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 12818 then 6 # (1 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 2 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 12840 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 12841 then 1 # (10 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 12842 then 5 # (2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 3 # (11 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ 2 # (14 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 12864 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12865 then 1 # (11 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 12888 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12889 then 1 # (12 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 23929 then
              if n <ᵇ 13392 then
                if n ≡ᵇ 12912 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 13344 then 1 # (10 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 13345 then 1 # (10 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 13368 then 1 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 13369 then 2 # (11 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 13392 then 1 # (12 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 23378 then 8 # ([]) ∷ 1 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 23400 then 1 # (8 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 23401 then 1 # (9 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 23402 then 8 # (1 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 23928 then 1 # (10 ∷ 4 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 245664 then
                if n ≡ᵇ 23929 then 1 # (10 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 23952 then 1 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 245640 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 245641 then 6 # ([]) ∷ 5 # (1 ∷ []) ∷ 3 # (6 ∷ 3 ∷ []) ∷ 2 # (12 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 1 # (13 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 245642 then 2 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 245664 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 245665 then 6 # (1 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 2 # (13 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 245688 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 245689 then 5 # (2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 4 ∷ []) ∷ 3 # (11 ∷ []) ∷ 1 # (11 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 2 # (14 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 245712 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 246192 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                []

  h1 : Matrix
  h1 k = table1 (code k)

  private
    table2 : ℕ → Chain
    table2 n =
      if n <ᵇ 11714 then
        if n <ᵇ 817 then
          if n <ᵇ 624 then
            if n <ᵇ 554 then
              if n <ᵇ 147 then
                if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
                if n ≡ᵇ 49 then 1 # ([]) ∷ [] else
                if n ≡ᵇ 120 then 1 # (1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 147 then 3 # ([]) ∷ 2 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 171 then 3 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 218 then 2 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 552 then 0 # (2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 580 then
                if n ≡ᵇ 554 then 1 # (2 ∷ []) ∷ 0 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 576 then 0 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 578 then 1 # (3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 580 then 3 # (3 ∷ []) ∷ 2 # (5 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 600 then 0 # (4 ∷ []) ∷ [] else
                if n ≡ᵇ 601 then 1 # (2 ∷ 1 ∷ []) ∷ 0 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 604 then 4 # ([]) ∷ 5 # ([]) ∷ [] else
                []
          else
            if n <ᵇ 696 then
              if n <ᵇ 628 then
                if n ≡ᵇ 624 then 0 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 625 then 1 # (3 ∷ 1 ∷ []) ∷ 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 626 then 1 # (4 ∷ 1 ∷ []) ∷ 1 # (5 ∷ []) ∷ 0 # (8 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 628 then 4 # (1 ∷ []) ∷ 5 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 648 then 0 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 672 then 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 675 then 3 # (2 ∷ []) ∷ 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 3 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 744 then
                if n ≡ᵇ 696 then 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 699 then 3 # (2 ∷ 1 ∷ []) ∷ 0 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 720 then 0 # (9 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 744 then 0 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 768 then 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 792 then 0 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 816 then 0 # (13 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 1297 then
            if n <ᵇ 1177 then
              if n <ᵇ 888 then
                if n ≡ᵇ 817 then 3 # (3 ∷ 1 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 840 then 0 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 864 then 0 # (15 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 888 then 0 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 1105 then 1 # (4 ∷ []) ∷ 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 1129 then 1 # (4 ∷ 1 ∷ []) ∷ 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 1153 then 1 # (6 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1225 then
                if n ≡ᵇ 1177 then 1 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 1201 then 1 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 1203 then 4 # ([]) ∷ 5 # ([]) ∷ 3 # (4 ∷ []) ∷ 1 # (12 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1225 then 1 # (8 ∷ 1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 1227 then 4 # (1 ∷ []) ∷ 5 # (1 ∷ []) ∷ 3 # (5 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 1249 then 1 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 1273 then 1 # (11 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 2784 then
              if n <ᵇ 1728 then
                if n ≡ᵇ 1297 then 1 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 1321 then 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 1657 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1728 then 1 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1729 then 1 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2232 then 1 # (8 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2760 then 1 # (10 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 11690 then
                if n ≡ᵇ 2784 then 1 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2808 then 1 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 11688 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11689 then 2 # ([]) ∷ [] else
                []
              else
                if n ≡ᵇ 11690 then 2 # (1 ∷ []) ∷ 1 # (4 ∷ 2 ∷ []) ∷ 0 # (7 ∷ 2 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 11691 then 2 # (3 ∷ 1 ∷ []) ∷ 2 # (4 ∷ []) ∷ 1 # (8 ∷ 1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 11712 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11713 then 2 # (1 ∷ []) ∷ [] else
                []
      else
        if n <ᵇ 12288 then
          if n <ᵇ 11809 then
            if n <ᵇ 11761 then
              if n <ᵇ 11737 then
                if n ≡ᵇ 11714 then 1 # (5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11715 then 2 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 11736 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 11737 then 2 # (2 ∷ []) ∷ [] else
                if n ≡ᵇ 11738 then 1 # (6 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 1 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 0 # (9 ∷ 2 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 11739 then 2 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 11760 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 11784 then
                if n ≡ᵇ 11761 then 2 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 11762 then 2 # (3 ∷ 1 ∷ []) ∷ 1 # (7 ∷ 2 ∷ []) ∷ 0 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 11763 then 3 # (3 ∷ 1 ∷ []) ∷ 2 # (7 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 11784 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11786 then 1 # (8 ∷ 2 ∷ []) ∷ 0 # (9 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 11787 then 6 # ([]) ∷ 2 # (8 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 11808 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 11928 then
              if n <ᵇ 11834 then
                if n ≡ᵇ 11809 then 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 3 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 11810 then 2 # (4 ∷ 2 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 11832 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 11834 then 1 # (10 ∷ 2 ∷ []) ∷ 0 # (10 ∷ 5 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 11856 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11880 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 11904 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 12264 then
                if n ≡ᵇ 11928 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 12240 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12242 then 1 # (6 ∷ 3 ∷ []) ∷ 0 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 12243 then 2 # (6 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 12264 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12265 then 2 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 12266 then 1 # (7 ∷ 3 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 12267 then 2 # (7 ∷ 1 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 12816 then
            if n <ᵇ 12360 then
              if n <ᵇ 12313 then
                if n ≡ᵇ 12288 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12290 then 1 # (8 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12312 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 12313 then 2 # (5 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 12314 then 1 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12336 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12338 then 1 # (10 ∷ 3 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 12408 then
                if n ≡ᵇ 12360 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12361 then 2 # (5 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 12384 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 12408 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12792 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12793 then 1 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 4 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 12794 then 4 # ([]) ∷ 1 # (8 ∷ 4 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 13344 then
              if n <ᵇ 12840 then
                if n ≡ᵇ 12816 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12817 then 1 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12818 then 4 # (1 ∷ []) ∷ 1 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 12840 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12841 then 1 # (10 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 12864 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 12888 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 245640 then
                if n ≡ᵇ 13344 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 13368 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 23377 then 4 # ([]) ∷ [] else
                if n ≡ᵇ 23401 then 4 # (1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 245640 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 245641 then 6 # ([]) ∷ 1 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 245664 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 245688 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                []

  h2 : Matrix
  h2 k = table2 (code k)

  private
    table3 : ℕ → Chain
    table3 n =
      if n <ᵇ 11736 then
        if n <ᵇ 768 then
          if n <ᵇ 624 then
            if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
            if n ≡ᵇ 552 then 0 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 576 then 0 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 600 then 0 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 602 then 2 # (2 ∷ 1 ∷ []) ∷ 0 # (12 ∷ []) ∷ [] else
            if n ≡ᵇ 603 then 4 # ([]) ∷ 5 # ([]) ∷ [] else
            []
          else
            if n <ᵇ 672 then
              if n ≡ᵇ 624 then 0 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 625 then 1 # ([]) ∷ [] else
              if n ≡ᵇ 648 then 0 # (6 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 672 then 0 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 696 then 0 # (8 ∷ []) ∷ [] else
              if n ≡ᵇ 720 then 0 # (9 ∷ []) ∷ [] else
              if n ≡ᵇ 744 then 1 # (2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 1225 then
            if n <ᵇ 840 then
              if n ≡ᵇ 768 then 1 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 792 then 0 # (12 ∷ []) ∷ [] else
              if n ≡ᵇ 816 then 1 # (5 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 840 then 0 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 864 then 0 # (15 ∷ []) ∷ [] else
              if n ≡ᵇ 1130 then 2 # (5 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1154 then 2 # (6 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 11689 then
              if n ≡ᵇ 1225 then 2 # (3 ∷ 1 ∷ []) ∷ 2 # (4 ∷ []) ∷ 1 # (5 ∷ []) ∷ 0 # (10 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1273 then 3 # (1 ∷ []) ∷ 2 # (5 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 11688 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 11689 then 2 # ([]) ∷ [] else
              if n ≡ᵇ 11690 then 3 # ([]) ∷ 1 # (6 ∷ []) ∷ 0 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 11712 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 11713 then 2 # (1 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 12289 then
          if n <ᵇ 11856 then
            if n <ᵇ 11761 then
              if n ≡ᵇ 11736 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 11737 then 2 # (2 ∷ []) ∷ 1 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 11760 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 11761 then 2 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 11784 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 11808 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 11832 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 12240 then
              if n ≡ᵇ 11856 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 11880 then 1 # (4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 11904 then 1 # (5 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 12240 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 12264 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 12265 then 2 # (3 ∷ 1 ∷ []) ∷ 1 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 12288 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 12793 then
            if n <ᵇ 12336 then
              if n ≡ᵇ 12289 then 1 # (6 ∷ []) ∷ 0 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 12312 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 12313 then 2 # (5 ∷ 1 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 12336 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 12360 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 12384 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 12792 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 12864 then
              if n ≡ᵇ 12793 then 4 # ([]) ∷ [] else
              if n ≡ᵇ 12816 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 12840 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 12864 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 13344 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 245640 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 245664 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []

  h3 : Matrix
  h3 k = table3 (code k)

  module C0 where
    start : Matrix
    start _ = []

    module Strand = Step P0 P0 P1 R0 R1 start h0

    positive : Key → Bool
    positive (_ # []) = true
    positive (_ # (8 ∷ [])) = true
    positive t = Strand.test t

    contract : check P0 19 positive ≡ true
    contract = refl

    cycles : underBound (count P1) Strand.cycle ≡ true
    cycles = refl

  module C1 where
    module Strand = Step P0 P1 P2 R1 R2 h0 h1

    contract : check P1 19 Strand.test ≡ true
    contract = refl

    cycles : underBound (count P2) Strand.cycle ≡ true
    cycles = refl

  module C2 where
    module Strand = Step P1 P2 P3 R2 R3 h1 h2

    contract : check P2 19 Strand.test ≡ true
    contract = refl

    cycles : underBound (count P3) Strand.cycle ≡ true
    cycles = refl

  module C3 where
    module Strand = Step P2 P3 P4 R3 R4 h2 h3

    contract : check P3 19 Strand.test ≡ true
    contract = refl

    cycles : underBound (count P4) Strand.cycle ≡ true
    cycles = refl

module Sphere where
  open import Cubical.Data.Bool.Base using (Bool; true; if_then_else_)
  open import Cubical.Data.Nat.Base using (ℕ; _+_; _·_; _≡ᵇ_; _<ᵇ_)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import SteenrodChains

  -- Shifts are internal degrees t. The sphere appears at shift 0,
  -- so an observation at layer s reads homotopy stem t − s.
  -- A column i # (a ∷ b ∷ []) means Sqᵃ Sqᵇ of observation i.
  radix : Word → ℕ
  radix [] = 0
  radix (a ∷ w) = a + 12 · radix w

  code : Key → ℕ
  code (i # w) = i + 24 · radix w

  P0 : Profile
  P0 = StableProfiles.P0

  R0 : Rows
  R0 _ = []

  P1 : Profile
  P1 = profile 4 λ n → if n ≡ᵇ 0 then 1 else if n ≡ᵇ 1 then 2 else if n ≡ᵇ 2 then 4 else if n ≡ᵇ 3 then 8 else 0

  R1 : Rows
  R1 0 = 0 # (1 ∷ []) ∷ []
  R1 1 = 0 # (2 ∷ []) ∷ []
  R1 2 = 0 # (4 ∷ []) ∷ []
  R1 3 = 0 # (8 ∷ []) ∷ []
  R1 _ = []

  P2 : Profile
  P2 = profile 6 λ n → if n ≡ᵇ 0 then 2 else if n ≡ᵇ 1 then 4 else if n ≡ᵇ 2 then 5 else if n ≡ᵇ 3 then 8 else if n ≡ᵇ 4 then 9 else if n ≡ᵇ 5 then 10 else 0

  R2 : Rows
  R2 0 = 0 # (1 ∷ []) ∷ []
  R2 1 = 1 # (2 ∷ []) ∷ 0 # (3 ∷ []) ∷ []
  R2 2 = 2 # (1 ∷ []) ∷ 1 # (2 ∷ 1 ∷ []) ∷ 0 # (4 ∷ []) ∷ []
  R2 3 = 2 # (4 ∷ []) ∷ 1 # (6 ∷ []) ∷ 0 # (7 ∷ []) ∷ []
  R2 4 = 3 # (1 ∷ []) ∷ 1 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (6 ∷ 2 ∷ []) ∷ 1 # (7 ∷ []) ∷ 0 # (8 ∷ []) ∷ []
  R2 5 = 3 # (2 ∷ []) ∷ 2 # (4 ∷ 2 ∷ []) ∷ 0 # (7 ∷ 2 ∷ []) ∷ 1 # (8 ∷ []) ∷ []
  R2 _ = []

module SphereCheck where
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Bool.Base using (Bool; true; if_then_else_)
  open import Cubical.Data.Nat.Base using (ℕ; _+_; _·_; _≡ᵇ_; _<ᵇ_)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import SteenrodChains
  open Sphere

  -- Sparse values of h on the admissible basis, indexed by generator
  -- and base-12 word code. Omitted entries are zero. The final tests
  -- check d² = 0 on generators and dh + hd = 1 on every positive strand.

  private
    table0 : ℕ → Chain
    table0 n =
      if n <ᵇ 456 then
        if n <ᵇ 192 then
          if n <ᵇ 96 then
            if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
            if n ≡ᵇ 48 then 1 # ([]) ∷ [] else
            if n ≡ᵇ 72 then 1 # (1 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 96 then 2 # ([]) ∷ [] else
            if n ≡ᵇ 120 then 2 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 144 then 2 # (2 ∷ []) ∷ 0 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 168 then 2 # (3 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 360 then
            if n ≡ᵇ 192 then 3 # ([]) ∷ [] else
            if n ≡ᵇ 216 then 3 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 240 then 3 # (2 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
            if n ≡ᵇ 336 then 0 # (2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 360 then 1 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 384 then 0 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 408 then 0 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 432 then 0 # (6 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 768 then
          if n <ᵇ 672 then
            if n ≡ᵇ 456 then 0 # (7 ∷ []) ∷ [] else
            if n ≡ᵇ 480 then 0 # (8 ∷ []) ∷ [] else
            if n ≡ᵇ 504 then 0 # (9 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 672 then 1 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 696 then 1 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 720 then 1 # (6 ∷ []) ∷ [] else
            if n ≡ᵇ 744 then 2 # (5 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 4152 then
            if n ≡ᵇ 768 then 1 # (8 ∷ []) ∷ [] else
            if n ≡ᵇ 1008 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
            if n ≡ᵇ 1032 then 2 # (6 ∷ []) ∷ [] else
            if n ≡ᵇ 4128 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 4152 then 1 # (4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 4176 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 4200 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 4464 then 1 # (6 ∷ 2 ∷ []) ∷ [] else
            []

  h0 : Matrix
  h0 k = table0 (code k)

  private
    table1 : ℕ → Chain
    table1 n =
      if n <ᵇ 409 then
        if n <ᵇ 338 then
          if n <ᵇ 98 then
            if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
            if n ≡ᵇ 72 then 1 # ([]) ∷ [] else
            if n ≡ᵇ 73 then 1 # (1 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 98 then 3 # ([]) ∷ [] else
            if n ≡ᵇ 169 then 3 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 336 then 0 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 337 then 2 # ([]) ∷ [] else
            []
        else
          if n <ᵇ 384 then
            if n ≡ᵇ 338 then 2 # (2 ∷ []) ∷ 1 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 360 then 0 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 361 then 2 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 362 then 2 # (3 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 384 then 0 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 385 then 1 # (2 ∷ 1 ∷ []) ∷ [] else
            if n ≡ᵇ 386 then 4 # ([]) ∷ 3 # (1 ∷ []) ∷ 2 # (4 ∷ []) ∷ 0 # (7 ∷ []) ∷ [] else
            if n ≡ᵇ 408 then 1 # (3 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 696 then
          if n <ᵇ 456 then
            if n ≡ᵇ 409 then 1 # (3 ∷ 1 ∷ []) ∷ [] else
            if n ≡ᵇ 410 then 4 # (1 ∷ []) ∷ 2 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 432 then 0 # (6 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 456 then 0 # (7 ∷ []) ∷ [] else
            if n ≡ᵇ 457 then 4 # (1 ∷ []) ∷ 3 # (2 ∷ []) ∷ 2 # (5 ∷ []) ∷ 0 # (8 ∷ []) ∷ [] else
            if n ≡ᵇ 480 then 0 # (8 ∷ []) ∷ [] else
            if n ≡ᵇ 674 then 5 # ([]) ∷ [] else
            []
        else
          if n <ᵇ 4129 then
            if n ≡ᵇ 696 then 1 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 697 then 1 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 1008 then 1 # (6 ∷ []) ∷ [] else
            if n ≡ᵇ 4128 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 4129 then 4 # ([]) ∷ 3 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 4152 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 4153 then 4 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 4176 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
            []

  h1 : Matrix
  h1 k = table1 (code k)

  module C0 where
    start : Matrix
    start _ = []

    module Strand = Step P0 P0 P1 R0 R1 start h0

    positive : Key → Bool
    positive (_ # []) = true
    positive t = Strand.test t

    contract : check P0 10 positive ≡ true
    contract = refl

    cycles : underBound (count P1) Strand.cycle ≡ true
    cycles = refl

  module C1 where
    module Strand = Step P0 P1 P2 R1 R2 h0 h1

    contract : check P1 10 Strand.test ≡ true
    contract = refl

    cycles : underBound (count P2) Strand.cycle ≡ true
    cycles = refl
