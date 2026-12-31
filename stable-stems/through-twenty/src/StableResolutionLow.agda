{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableResolutionLow where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; if_then_else_)
open import Cubical.Data.Nat.Base using (ℕ; _≡ᵇ_; _<ᵇ_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import SteenrodChains
open import StableProfiles

-- Sparse values of h on the admissible basis, indexed by generator
-- and base-34 word code. Omitted entries are zero. The final tests
-- check d² = 0 on generators and dh + hd = 1 on every positive strand.

private
  table0 : ℕ → Chain
  table0 n =
    if n <ᵇ 31632 then
      if n <ᵇ 3912 then
        if n <ᵇ 1824 then
          if n <ᵇ 888 then
            if n <ᵇ 408 then
              if n <ᵇ 216 then
                if n <ᵇ 120 then
                  if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
                  if n ≡ᵇ 48 then 1 # ([]) ∷ [] else
                  if n ≡ᵇ 72 then 1 # (1 ∷ []) ∷ [] else
                  if n ≡ᵇ 96 then 2 # ([]) ∷ [] else
                  []
                else
                  if n ≡ᵇ 120 then 2 # (1 ∷ []) ∷ [] else
                  if n ≡ᵇ 144 then 2 # (2 ∷ []) ∷ 0 # (5 ∷ []) ∷ [] else
                  if n ≡ᵇ 168 then 2 # (3 ∷ []) ∷ [] else
                  if n ≡ᵇ 192 then 3 # ([]) ∷ [] else
                  []
              else
                if n <ᵇ 312 then
                  if n ≡ᵇ 216 then 3 # (1 ∷ []) ∷ [] else
                  if n ≡ᵇ 240 then 3 # (2 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                  if n ≡ᵇ 264 then 3 # (3 ∷ []) ∷ [] else
                  if n ≡ᵇ 288 then 3 # (4 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 312 then 3 # (5 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                  if n ≡ᵇ 336 then 3 # (6 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                  if n ≡ᵇ 360 then 3 # (7 ∷ []) ∷ [] else
                  if n ≡ᵇ 384 then 4 # ([]) ∷ [] else
                  []
            else
              if n <ᵇ 600 then
                if n <ᵇ 504 then
                  if n ≡ᵇ 408 then 4 # (1 ∷ []) ∷ [] else
                  if n ≡ᵇ 432 then 4 # (2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                  if n ≡ᵇ 456 then 4 # (3 ∷ []) ∷ [] else
                  if n ≡ᵇ 480 then 4 # (4 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 504 then 4 # (5 ∷ []) ∷ 1 # (19 ∷ []) ∷ [] else
                  if n ≡ᵇ 528 then 4 # (6 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                  if n ≡ᵇ 552 then 4 # (7 ∷ []) ∷ [] else
                  if n ≡ᵇ 576 then 4 # (8 ∷ []) ∷ 2 # (20 ∷ []) ∷ 1 # (22 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 696 then
                  if n ≡ᵇ 600 then 4 # (9 ∷ []) ∷ 2 # (21 ∷ []) ∷ 1 # (23 ∷ []) ∷ [] else
                  if n ≡ᵇ 624 then 4 # (7 ∷ 3 ∷ []) ∷ 4 # (10 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 2 # (22 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                  if n ≡ᵇ 648 then 4 # (11 ∷ []) ∷ 2 # (23 ∷ []) ∷ [] else
                  if n ≡ᵇ 672 then 4 # (12 ∷ []) ∷ 2 # (22 ∷ 2 ∷ []) ∷ 0 # (22 ∷ 5 ∷ []) ∷ 2 # (23 ∷ 1 ∷ []) ∷ 1 # (26 ∷ []) ∷ 0 # (27 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 696 then 4 # (13 ∷ []) ∷ 2 # (23 ∷ 2 ∷ []) ∷ 0 # (23 ∷ 5 ∷ []) ∷ 1 # (27 ∷ []) ∷ [] else
                  if n ≡ᵇ 720 then 4 # (14 ∷ []) ∷ 2 # (23 ∷ 3 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ 0 # (29 ∷ []) ∷ [] else
                  if n ≡ᵇ 744 then 4 # (15 ∷ []) ∷ [] else
                  if n ≡ᵇ 768 then 5 # ([]) ∷ [] else
                  if n ≡ᵇ 864 then 0 # (2 ∷ []) ∷ [] else
                  []
          else
            if n <ᵇ 1272 then
              if n <ᵇ 1080 then
                if n <ᵇ 984 then
                  if n ≡ᵇ 888 then 1 # (2 ∷ []) ∷ [] else
                  if n ≡ᵇ 912 then 0 # (4 ∷ []) ∷ [] else
                  if n ≡ᵇ 936 then 0 # (5 ∷ []) ∷ [] else
                  if n ≡ᵇ 960 then 0 # (6 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 984 then 0 # (7 ∷ []) ∷ [] else
                  if n ≡ᵇ 1008 then 0 # (8 ∷ []) ∷ [] else
                  if n ≡ᵇ 1032 then 0 # (9 ∷ []) ∷ [] else
                  if n ≡ᵇ 1056 then 0 # (10 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 1176 then
                  if n ≡ᵇ 1080 then 0 # (11 ∷ []) ∷ [] else
                  if n ≡ᵇ 1104 then 0 # (12 ∷ []) ∷ [] else
                  if n ≡ᵇ 1128 then 0 # (13 ∷ []) ∷ [] else
                  if n ≡ᵇ 1152 then 0 # (14 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1176 then 0 # (15 ∷ []) ∷ [] else
                  if n ≡ᵇ 1200 then 0 # (16 ∷ []) ∷ [] else
                  if n ≡ᵇ 1224 then 0 # (17 ∷ []) ∷ [] else
                  if n ≡ᵇ 1248 then 0 # (18 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 1464 then
                if n <ᵇ 1368 then
                  if n ≡ᵇ 1272 then 0 # (19 ∷ []) ∷ [] else
                  if n ≡ᵇ 1296 then 0 # (20 ∷ []) ∷ [] else
                  if n ≡ᵇ 1320 then 0 # (21 ∷ []) ∷ [] else
                  if n ≡ᵇ 1344 then 0 # (22 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1368 then 0 # (23 ∷ []) ∷ [] else
                  if n ≡ᵇ 1392 then 0 # (24 ∷ []) ∷ [] else
                  if n ≡ᵇ 1416 then 0 # (25 ∷ []) ∷ [] else
                  if n ≡ᵇ 1440 then 0 # (26 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 1560 then
                  if n ≡ᵇ 1464 then 0 # (27 ∷ []) ∷ [] else
                  if n ≡ᵇ 1488 then 0 # (28 ∷ []) ∷ [] else
                  if n ≡ᵇ 1512 then 0 # (29 ∷ []) ∷ [] else
                  if n ≡ᵇ 1536 then 0 # (30 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1560 then 0 # (31 ∷ []) ∷ [] else
                  if n ≡ᵇ 1728 then 1 # (4 ∷ []) ∷ [] else
                  if n ≡ᵇ 1752 then 1 # (5 ∷ []) ∷ [] else
                  if n ≡ᵇ 1776 then 1 # (6 ∷ []) ∷ [] else
                  if n ≡ᵇ 1800 then 2 # (5 ∷ []) ∷ [] else
                  []
        else
          if n <ᵇ 2832 then
            if n <ᵇ 2208 then
              if n <ᵇ 2016 then
                if n <ᵇ 1920 then
                  if n ≡ᵇ 1824 then 1 # (8 ∷ []) ∷ [] else
                  if n ≡ᵇ 1848 then 1 # (9 ∷ []) ∷ [] else
                  if n ≡ᵇ 1872 then 1 # (10 ∷ []) ∷ [] else
                  if n ≡ᵇ 1896 then 1 # (11 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1920 then 1 # (12 ∷ []) ∷ [] else
                  if n ≡ᵇ 1944 then 1 # (13 ∷ []) ∷ [] else
                  if n ≡ᵇ 1968 then 1 # (14 ∷ []) ∷ [] else
                  if n ≡ᵇ 1992 then 1 # (15 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 2112 then
                  if n ≡ᵇ 2016 then 1 # (16 ∷ []) ∷ [] else
                  if n ≡ᵇ 2040 then 1 # (17 ∷ []) ∷ [] else
                  if n ≡ᵇ 2064 then 1 # (18 ∷ []) ∷ [] else
                  if n ≡ᵇ 2088 then 1 # (19 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 2112 then 1 # (20 ∷ []) ∷ [] else
                  if n ≡ᵇ 2136 then 1 # (21 ∷ []) ∷ [] else
                  if n ≡ᵇ 2160 then 1 # (22 ∷ []) ∷ [] else
                  if n ≡ᵇ 2184 then 1 # (23 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 2616 then
                if n <ᵇ 2304 then
                  if n ≡ᵇ 2208 then 1 # (24 ∷ []) ∷ [] else
                  if n ≡ᵇ 2232 then 1 # (25 ∷ []) ∷ [] else
                  if n ≡ᵇ 2256 then 1 # (26 ∷ []) ∷ [] else
                  if n ≡ᵇ 2280 then 1 # (27 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 2304 then 1 # (28 ∷ []) ∷ [] else
                  if n ≡ᵇ 2328 then 1 # (29 ∷ []) ∷ [] else
                  if n ≡ᵇ 2352 then 1 # (30 ∷ []) ∷ [] else
                  if n ≡ᵇ 2592 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 2712 then
                  if n ≡ᵇ 2616 then 2 # (6 ∷ []) ∷ [] else
                  if n ≡ᵇ 2640 then 1 # (8 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 2664 then 2 # (7 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 2688 then 1 # (10 ∷ 1 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 2712 then 1 # (11 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 2736 then 1 # (12 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 2760 then 2 # (9 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 2784 then 3 # (6 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 2808 then 3 # (7 ∷ 3 ∷ []) ∷ [] else
                  []
          else
            if n <ᵇ 3504 then
              if n <ᵇ 3024 then
                if n <ᵇ 2928 then
                  if n ≡ᵇ 2832 then 1 # (16 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 2856 then 3 # (9 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 2880 then 1 # (18 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 2904 then 1 # (19 ∷ 1 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 2928 then 1 # (20 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 2952 then 3 # (13 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 2976 then 4 # (6 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 3000 then 4 # (7 ∷ 3 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 3120 then
                  if n ≡ᵇ 3024 then 1 # (24 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 3048 then 4 # (9 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 3072 then 1 # (26 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 3096 then 1 # (27 ∷ 1 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 3120 then 1 # (28 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 3144 then 4 # (13 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 3456 then 2 # (8 ∷ []) ∷ [] else
                  if n ≡ᵇ 3480 then 2 # (9 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 3696 then
                if n <ᵇ 3600 then
                  if n ≡ᵇ 3504 then 2 # (10 ∷ []) ∷ [] else
                  if n ≡ᵇ 3528 then 2 # (11 ∷ []) ∷ [] else
                  if n ≡ᵇ 3552 then 2 # (12 ∷ []) ∷ [] else
                  if n ≡ᵇ 3576 then 2 # (13 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 3600 then 2 # (14 ∷ []) ∷ [] else
                  if n ≡ᵇ 3624 then 3 # (11 ∷ []) ∷ [] else
                  if n ≡ᵇ 3648 then 2 # (16 ∷ []) ∷ [] else
                  if n ≡ᵇ 3672 then 2 # (17 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 3792 then
                  if n ≡ᵇ 3696 then 2 # (18 ∷ []) ∷ [] else
                  if n ≡ᵇ 3720 then 2 # (19 ∷ []) ∷ [] else
                  if n ≡ᵇ 3744 then 2 # (20 ∷ []) ∷ [] else
                  if n ≡ᵇ 3768 then 2 # (21 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 3792 then 2 # (22 ∷ []) ∷ [] else
                  if n ≡ᵇ 3816 then 2 # (23 ∷ []) ∷ [] else
                  if n ≡ᵇ 3840 then 2 # (24 ∷ []) ∷ [] else
                  if n ≡ᵇ 3864 then 2 # (25 ∷ []) ∷ [] else
                  if n ≡ᵇ 3888 then 2 # (26 ∷ []) ∷ [] else
                  []
      else
        if n <ᵇ 29496 then
          if n <ᵇ 5496 then
            if n <ᵇ 4656 then
              if n <ᵇ 4464 then
                if n <ᵇ 4368 then
                  if n ≡ᵇ 3912 then 2 # (27 ∷ []) ∷ [] else
                  if n ≡ᵇ 3936 then 2 # (28 ∷ []) ∷ [] else
                  if n ≡ᵇ 4320 then 2 # (10 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4344 then 2 # (11 ∷ 1 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 4368 then 2 # (12 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4392 then 2 # (11 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 4416 then 2 # (14 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4440 then 2 # (15 ∷ 1 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 4560 then
                  if n ≡ᵇ 4464 then 2 # (16 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4488 then 3 # (13 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4512 then 2 # (18 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4536 then 2 # (19 ∷ 1 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 4560 then 2 # (20 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4584 then 2 # (21 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4608 then 2 # (22 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4632 then 2 # (23 ∷ 1 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 5280 then
                if n <ᵇ 5184 then
                  if n ≡ᵇ 4656 then 2 # (24 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4680 then 2 # (25 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4704 then 2 # (26 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 4728 then 2 # (27 ∷ 1 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 5184 then 2 # (12 ∷ 2 ∷ []) ∷ 0 # (12 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 5208 then 2 # (12 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 5232 then 3 # (12 ∷ []) ∷ 2 # (15 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 5256 then 3 # (13 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 5376 then
                  if n ≡ᵇ 5280 then 2 # (16 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 5304 then 3 # (14 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 5328 then 2 # (18 ∷ 2 ∷ []) ∷ 0 # (18 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 5352 then 3 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 7 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 5376 then 2 # (20 ∷ 2 ∷ []) ∷ 0 # (20 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 5400 then 2 # (21 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 5424 then 2 # (22 ∷ 2 ∷ []) ∷ 0 # (22 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 5448 then 2 # (23 ∷ 2 ∷ []) ∷ 0 # (23 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 5472 then 2 # (24 ∷ 2 ∷ []) ∷ 0 # (24 ∷ 5 ∷ []) ∷ [] else
                  []
          else
            if n <ᵇ 6960 then
              if n <ᵇ 6192 then
                if n <ᵇ 6096 then
                  if n ≡ᵇ 5496 then 2 # (25 ∷ 2 ∷ []) ∷ 0 # (25 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 5520 then 2 # (26 ∷ 2 ∷ []) ∷ 0 # (26 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 6048 then 2 # (14 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 6072 then 3 # (14 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 6096 then 2 # (16 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 6120 then 3 # (15 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 6144 then 2 # (18 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 6168 then 2 # (19 ∷ 3 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 6288 then
                  if n ≡ᵇ 6192 then 2 # (20 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 6216 then 3 # (17 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 6240 then 2 # (22 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 6264 then 2 # (23 ∷ 3 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 6288 then 2 # (24 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 6312 then 2 # (25 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 6912 then 3 # (16 ∷ []) ∷ [] else
                  if n ≡ᵇ 6936 then 3 # (17 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 7800 then
                if n <ᵇ 7056 then
                  if n ≡ᵇ 6960 then 3 # (18 ∷ []) ∷ [] else
                  if n ≡ᵇ 6984 then 3 # (19 ∷ []) ∷ [] else
                  if n ≡ᵇ 7008 then 3 # (20 ∷ []) ∷ [] else
                  if n ≡ᵇ 7032 then 3 # (21 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 7056 then 3 # (22 ∷ []) ∷ [] else
                  if n ≡ᵇ 7080 then 3 # (23 ∷ []) ∷ [] else
                  if n ≡ᵇ 7104 then 3 # (24 ∷ []) ∷ [] else
                  if n ≡ᵇ 7776 then 3 # (18 ∷ 1 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 7896 then
                  if n ≡ᵇ 7800 then 3 # (19 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 7824 then 3 # (20 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 7848 then 3 # (19 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 7872 then 3 # (22 ∷ 1 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 7896 then 3 # (23 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 8640 then 3 # (20 ∷ 2 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ [] else
                  if n ≡ᵇ 8664 then 3 # (20 ∷ 3 ∷ []) ∷ [] else
                  if n ≡ᵇ 8688 then 3 # (22 ∷ 2 ∷ []) ∷ 0 # (22 ∷ 9 ∷ []) ∷ [] else
                  if n ≡ᵇ 29472 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
                  []
        else
          if n <ᵇ 30528 then
            if n <ᵇ 29880 then
              if n <ᵇ 29688 then
                if n <ᵇ 29592 then
                  if n ≡ᵇ 29496 then 1 # (4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29520 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29544 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29568 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 29592 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29616 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29640 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29664 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 29784 then
                  if n ≡ᵇ 29688 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29712 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29736 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29760 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 29784 then 0 # (17 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29808 then 0 # (18 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29832 then 0 # (19 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29856 then 0 # (20 ∷ 2 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 30072 then
                if n <ᵇ 29976 then
                  if n ≡ᵇ 29880 then 0 # (21 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29904 then 0 # (22 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29928 then 0 # (23 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 29952 then 0 # (24 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 29976 then 0 # (25 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30000 then 0 # (26 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30024 then 0 # (27 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30048 then 0 # (28 ∷ 2 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 30408 then
                  if n ≡ᵇ 30072 then 0 # (29 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30336 then 1 # (6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30360 then 1 # (7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30384 then 1 # (8 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 30408 then 1 # (9 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30432 then 1 # (10 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30456 then 1 # (11 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30480 then 1 # (12 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30504 then 1 # (13 ∷ 2 ∷ []) ∷ [] else
                  []
          else
            if n <ᵇ 31224 then
              if n <ᵇ 30720 then
                if n <ᵇ 30624 then
                  if n ≡ᵇ 30528 then 1 # (14 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30552 then 1 # (15 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30576 then 1 # (16 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30600 then 1 # (17 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 30624 then 1 # (18 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30648 then 1 # (19 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30672 then 1 # (20 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30696 then 1 # (21 ∷ 2 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 30816 then
                  if n ≡ᵇ 30720 then 1 # (22 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30744 then 1 # (23 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30768 then 1 # (24 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30792 then 1 # (25 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 30816 then 1 # (26 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30840 then 1 # (27 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 30864 then 1 # (28 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 31200 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 31416 then
                if n <ᵇ 31320 then
                  if n ≡ᵇ 31224 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31248 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31272 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31296 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 31320 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31344 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31368 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31392 then 0 # (16 ∷ 4 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 31512 then
                  if n ≡ᵇ 31416 then 0 # (17 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31440 then 0 # (18 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31464 then 0 # (19 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31488 then 0 # (20 ∷ 4 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 31512 then 0 # (21 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31536 then 0 # (22 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31560 then 0 # (23 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31584 then 0 # (24 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31608 then 0 # (25 ∷ 4 ∷ []) ∷ [] else
                  []
    else
      if n <ᵇ 88488 then
        if n <ᵇ 59112 then
          if n <ᵇ 33792 then
            if n <ᵇ 32400 then
              if n <ᵇ 32208 then
                if n <ᵇ 32112 then
                  if n ≡ᵇ 31632 then 0 # (26 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 31656 then 0 # (27 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 32064 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32088 then 2 # (11 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 32112 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32136 then 2 # (11 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 32160 then 0 # (14 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32184 then 0 # (15 ∷ 5 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 32304 then
                  if n ≡ᵇ 32208 then 0 # (16 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32232 then 0 # (17 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32256 then 0 # (18 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32280 then 0 # (19 ∷ 5 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 32304 then 0 # (20 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32328 then 0 # (21 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32352 then 0 # (22 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32376 then 0 # (23 ∷ 5 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 33048 then
                if n <ᵇ 32952 then
                  if n ≡ᵇ 32400 then 0 # (24 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32424 then 0 # (25 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32448 then 0 # (26 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 32928 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 32952 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 32976 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 33000 then 0 # (15 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 33024 then 0 # (16 ∷ 6 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 33144 then
                  if n ≡ᵇ 33048 then 0 # (17 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 33072 then 0 # (18 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 33096 then 0 # (19 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 33120 then 0 # (20 ∷ 6 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 33144 then 0 # (21 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 33168 then 0 # (22 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 33192 then 0 # (23 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 33216 then 0 # (24 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 33240 then 0 # (25 ∷ 6 ∷ []) ∷ [] else
                  []
          else
            if n <ᵇ 34776 then
              if n <ᵇ 33984 then
                if n <ᵇ 33888 then
                  if n ≡ᵇ 33792 then 0 # (14 ∷ 7 ∷ []) ∷ [] else
                  if n ≡ᵇ 33816 then 0 # (15 ∷ 7 ∷ []) ∷ [] else
                  if n ≡ᵇ 33840 then 0 # (16 ∷ 7 ∷ []) ∷ [] else
                  if n ≡ᵇ 33864 then 0 # (17 ∷ 7 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 33888 then 0 # (18 ∷ 7 ∷ []) ∷ [] else
                  if n ≡ᵇ 33912 then 0 # (19 ∷ 7 ∷ []) ∷ [] else
                  if n ≡ᵇ 33936 then 0 # (20 ∷ 7 ∷ []) ∷ [] else
                  if n ≡ᵇ 33960 then 0 # (21 ∷ 7 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 34680 then
                  if n ≡ᵇ 33984 then 0 # (22 ∷ 7 ∷ []) ∷ [] else
                  if n ≡ᵇ 34008 then 0 # (23 ∷ 7 ∷ []) ∷ [] else
                  if n ≡ᵇ 34032 then 0 # (24 ∷ 7 ∷ []) ∷ [] else
                  if n ≡ᵇ 34656 then 0 # (16 ∷ 8 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 34680 then 0 # (17 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 34704 then 0 # (18 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 34728 then 0 # (19 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 34752 then 0 # (20 ∷ 8 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 36384 then
                if n <ᵇ 35544 then
                  if n ≡ᵇ 34776 then 0 # (21 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 34800 then 0 # (22 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 34824 then 0 # (23 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 35520 then 0 # (18 ∷ 9 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 35544 then 3 # (19 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 35568 then 0 # (20 ∷ 9 ∷ []) ∷ [] else
                  if n ≡ᵇ 35592 then 0 # (21 ∷ 9 ∷ []) ∷ [] else
                  if n ≡ᵇ 35616 then 0 # (22 ∷ 9 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 58992 then
                  if n ≡ᵇ 36384 then 0 # (20 ∷ 10 ∷ []) ∷ [] else
                  if n ≡ᵇ 36408 then 0 # (21 ∷ 10 ∷ []) ∷ [] else
                  if n ≡ᵇ 58944 then 1 # (8 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 58968 then 1 # (9 ∷ 4 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 58992 then 1 # (10 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59016 then 1 # (11 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59040 then 1 # (12 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59064 then 1 # (13 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59088 then 1 # (14 ∷ 4 ∷ []) ∷ [] else
                  []
        else
          if n <ᵇ 60792 then
            if n <ᵇ 59904 then
              if n <ᵇ 59304 then
                if n <ᵇ 59208 then
                  if n ≡ᵇ 59112 then 1 # (15 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59136 then 1 # (16 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59160 then 1 # (17 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59184 then 1 # (18 ∷ 4 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 59208 then 1 # (19 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59232 then 1 # (20 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59256 then 1 # (21 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59280 then 1 # (22 ∷ 4 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 59808 then
                  if n ≡ᵇ 59304 then 1 # (23 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59328 then 1 # (24 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59352 then 1 # (25 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 59376 then 1 # (26 ∷ 4 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 59808 then 1 # (10 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 59832 then 1 # (11 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 59856 then 1 # (12 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 59880 then 2 # (11 ∷ 5 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 60096 then
                if n <ᵇ 60000 then
                  if n ≡ᵇ 59904 then 1 # (14 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 59928 then 1 # (15 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 59952 then 1 # (16 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 59976 then 1 # (17 ∷ 5 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 60000 then 1 # (18 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 60024 then 1 # (19 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 60048 then 1 # (20 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 60072 then 1 # (21 ∷ 5 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 60672 then
                  if n ≡ᵇ 60096 then 1 # (22 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 60120 then 1 # (23 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 60144 then 1 # (24 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 60168 then 1 # (25 ∷ 5 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 60672 then 1 # (12 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 60696 then 2 # (12 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 60720 then 1 # (14 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 60744 then 1 # (15 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 60768 then 1 # (16 ∷ 6 ∷ []) ∷ [] else
                  []
          else
            if n <ᵇ 61728 then
              if n <ᵇ 61536 then
                if n <ᵇ 60888 then
                  if n ≡ᵇ 60792 then 1 # (17 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 60816 then 1 # (18 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 60840 then 1 # (19 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 60864 then 1 # (20 ∷ 6 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 60888 then 1 # (21 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 60912 then 1 # (22 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 60936 then 1 # (23 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 60960 then 1 # (24 ∷ 6 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 61632 then
                  if n ≡ᵇ 61536 then 2 # (14 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 61560 then 2 # (15 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 61584 then 2 # (16 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 61608 then 2 # (17 ∷ 5 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 61632 then 2 # (18 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 61656 then 2 # (19 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 61680 then 2 # (20 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 61704 then 2 # (21 ∷ 5 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 62544 then
                if n <ᵇ 62448 then
                  if n ≡ᵇ 61728 then 2 # (22 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 61752 then 2 # (23 ∷ 5 ∷ []) ∷ [] else
                  if n ≡ᵇ 62400 then 1 # (16 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 62424 then 1 # (17 ∷ 8 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 62448 then 1 # (18 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 62472 then 1 # (19 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 62496 then 1 # (20 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 62520 then 1 # (21 ∷ 8 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 63336 then
                  if n ≡ᵇ 62544 then 1 # (22 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 63264 then 1 # (18 ∷ 9 ∷ []) ∷ [] else
                  if n ≡ᵇ 63288 then 1 # (19 ∷ 9 ∷ []) ∷ [] else
                  if n ≡ᵇ 63312 then 1 # (20 ∷ 9 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 63336 then 1 # (21 ∷ 9 ∷ []) ∷ [] else
                  if n ≡ᵇ 64128 then 1 # (20 ∷ 10 ∷ []) ∷ [] else
                  if n ≡ᵇ 88416 then 1 # (12 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 88440 then 2 # (12 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 88464 then 1 # (14 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  []
      else
        if n <ᵇ 1003440 then
          if n <ᵇ 118776 then
            if n <ᵇ 89448 then
              if n <ᵇ 88680 then
                if n <ᵇ 88584 then
                  if n ≡ᵇ 88488 then 1 # (15 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 88512 then 1 # (16 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 88536 then 1 # (17 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 88560 then 1 # (18 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 88584 then 1 # (19 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 88608 then 1 # (20 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 88632 then 1 # (21 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 88656 then 1 # (22 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 89352 then
                  if n ≡ᵇ 88680 then 1 # (23 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 89280 then 2 # (14 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 89304 then 2 # (15 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 89328 then 2 # (16 ∷ 6 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 89352 then 2 # (17 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 89376 then 2 # (18 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 89400 then 2 # (19 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 89424 then 2 # (20 ∷ 6 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 91008 then
                if n <ᵇ 90192 then
                  if n ≡ᵇ 89448 then 2 # (21 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 89472 then 2 # (22 ∷ 6 ∷ []) ∷ [] else
                  if n ≡ᵇ 90144 then 1 # (16 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 90168 then 2 # (16 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 90192 then 1 # (18 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 90216 then 1 # (19 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 90240 then 1 # (20 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 90264 then 1 # (21 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 117912 then
                  if n ≡ᵇ 91008 then 2 # (18 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 91032 then 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 91056 then 2 # (20 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                  if n ≡ᵇ 117888 then 2 # (16 ∷ 8 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 117912 then 2 # (17 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 117936 then 2 # (18 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 117960 then 2 # (19 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 117984 then 2 # (20 ∷ 8 ∷ []) ∷ [] else
                  if n ≡ᵇ 118752 then 2 # (18 ∷ 9 ∷ []) ∷ [] else
                  []
          else
            if n <ᵇ 1002600 then
              if n <ᵇ 1002408 then
                if n <ᵇ 1002312 then
                  if n ≡ᵇ 118776 then 2 # (19 ∷ 9 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002240 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002264 then 1 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002288 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1002312 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002336 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002360 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002384 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 1002504 then
                  if n ≡ᵇ 1002408 then 0 # (15 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002432 then 0 # (16 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002456 then 0 # (17 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002480 then 0 # (18 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1002504 then 0 # (19 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002528 then 0 # (20 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002552 then 0 # (21 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002576 then 0 # (22 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 1003224 then
                if n <ᵇ 1003128 then
                  if n ≡ᵇ 1002600 then 0 # (23 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002624 then 0 # (24 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1002648 then 0 # (25 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003104 then 1 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1003128 then 1 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003152 then 1 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003176 then 1 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003200 then 1 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 1003320 then
                  if n ≡ᵇ 1003224 then 1 # (15 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003248 then 1 # (16 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003272 then 1 # (17 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003296 then 1 # (18 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1003320 then 1 # (19 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003344 then 1 # (20 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003368 then 1 # (21 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003392 then 1 # (22 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003416 then 1 # (23 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  []
        else
          if n <ᵇ 1031760 then
            if n <ᵇ 1004904 then
              if n <ᵇ 1004136 then
                if n <ᵇ 1004040 then
                  if n ≡ᵇ 1003440 then 1 # (24 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003968 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1003992 then 0 # (13 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004016 then 0 # (14 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1004040 then 0 # (15 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004064 then 0 # (16 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004088 then 0 # (17 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004112 then 0 # (18 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 1004232 then
                  if n ≡ᵇ 1004136 then 0 # (19 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004160 then 0 # (20 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004184 then 0 # (21 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004208 then 0 # (22 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1004232 then 0 # (23 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004832 then 0 # (14 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004856 then 0 # (15 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004880 then 0 # (16 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 1005744 then
                if n <ᵇ 1005000 then
                  if n ≡ᵇ 1004904 then 0 # (17 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004928 then 0 # (18 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004952 then 0 # (19 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1004976 then 0 # (20 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1005000 then 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1005024 then 0 # (22 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1005696 then 0 # (16 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1005720 then 0 # (17 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 1006560 then
                  if n ≡ᵇ 1005744 then 0 # (18 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1005768 then 0 # (19 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1005792 then 0 # (20 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1005816 then 0 # (21 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1006560 then 0 # (18 ∷ 9 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1006584 then 0 # (19 ∷ 9 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1006608 then 0 # (20 ∷ 9 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1031712 then 1 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1031736 then 1 # (13 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  []
          else
            if n <ᵇ 1033440 then
              if n <ᵇ 1031952 then
                if n <ᵇ 1031856 then
                  if n ≡ᵇ 1031760 then 1 # (14 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1031784 then 1 # (15 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1031808 then 1 # (16 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1031832 then 1 # (17 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1031856 then 1 # (18 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1031880 then 1 # (19 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1031904 then 1 # (20 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1031928 then 1 # (21 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 1032648 then
                  if n ≡ᵇ 1031952 then 1 # (22 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1032576 then 1 # (14 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1032600 then 1 # (15 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1032624 then 1 # (16 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1032648 then 1 # (17 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1032672 then 1 # (18 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1032696 then 1 # (19 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1032720 then 1 # (20 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1032744 then 1 # (21 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                  []
            else
              if n <ᵇ 1061208 then
                if n <ᵇ 1033536 then
                  if n ≡ᵇ 1033440 then 1 # (16 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1033464 then 1 # (17 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1033488 then 1 # (18 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1033512 then 1 # (19 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 1033536 then 1 # (20 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1034304 then 1 # (18 ∷ 9 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1034328 then 1 # (19 ∷ 9 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 1061184 then 0 # (16 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                  []
              else
                if n <ᵇ 2004480 then
                  if n ≡ᵇ 1061208 then 0 # (17 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 1061232 then 0 # (18 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 1061256 then 0 # (19 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 1062048 then 0 # (18 ∷ 9 ∷ 4 ∷ []) ∷ [] else
                  []
                else
                  if n ≡ᵇ 2004480 then 1 # (16 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 2004504 then 1 # (17 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 2004528 then 1 # (18 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                  if n ≡ᵇ 34076544 then 0 # (16 ∷ 8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  if n ≡ᵇ 34076568 then 1 # (16 ∷ 8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                  []

h0 : Matrix
h0 k = table0 (code k)

private
  table1 : ℕ → Chain
  table1 n =
    if n <ᵇ 32065 then
      if n <ᵇ 6121 then
        if n <ᵇ 2593 then
          if n <ᵇ 1180 then
            if n <ᵇ 962 then
              if n <ᵇ 868 then
                if n <ᵇ 243 then
                  if n <ᵇ 169 then
                    if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
                    if n ≡ᵇ 72 then 1 # ([]) ∷ [] else
                    if n ≡ᵇ 73 then 1 # (1 ∷ []) ∷ [] else
                    if n ≡ᵇ 98 then 3 # ([]) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 169 then 3 # (1 ∷ []) ∷ [] else
                    if n ≡ᵇ 170 then 3 # (3 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                    if n ≡ᵇ 195 then 6 # ([]) ∷ [] else
                    if n ≡ᵇ 219 then 6 # (1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 864 then
                    if n ≡ᵇ 243 then 7 # (1 ∷ []) ∷ 6 # (2 ∷ []) ∷ 5 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (7 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 2 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ 0 # (16 ∷ []) ∷ [] else
                    if n ≡ᵇ 362 then 6 # (3 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 363 then 6 # (7 ∷ []) ∷ 1 # (19 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 388 then 10 # ([]) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 864 then 0 # (2 ∷ []) ∷ [] else
                    if n ≡ᵇ 865 then 2 # ([]) ∷ [] else
                    if n ≡ᵇ 866 then 2 # (2 ∷ []) ∷ 1 # (3 ∷ []) ∷ [] else
                    if n ≡ᵇ 867 then 4 # (2 ∷ []) ∷ 3 # (2 ∷ 1 ∷ []) ∷ 2 # (6 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 914 then
                  if n <ᵇ 891 then
                    if n ≡ᵇ 868 then 7 # (2 ∷ []) ∷ 5 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 5 # (9 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 888 then 0 # (3 ∷ []) ∷ [] else
                    if n ≡ᵇ 889 then 2 # (1 ∷ []) ∷ [] else
                    if n ≡ᵇ 890 then 2 # (3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 891 then 4 # (3 ∷ []) ∷ 3 # (3 ∷ 1 ∷ []) ∷ 2 # (7 ∷ []) ∷ [] else
                    if n ≡ᵇ 892 then 7 # (3 ∷ []) ∷ 6 # (3 ∷ 1 ∷ []) ∷ 4 # (11 ∷ []) ∷ 2 # (15 ∷ []) ∷ [] else
                    if n ≡ᵇ 912 then 0 # (4 ∷ []) ∷ [] else
                    if n ≡ᵇ 913 then 1 # (2 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 937 then
                    if n ≡ᵇ 914 then 4 # ([]) ∷ 3 # (1 ∷ []) ∷ 2 # (4 ∷ []) ∷ 0 # (7 ∷ []) ∷ [] else
                    if n ≡ᵇ 915 then 4 # (4 ∷ []) ∷ 2 # (7 ∷ 1 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 1 # (9 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                    if n ≡ᵇ 916 then 9 # (1 ∷ []) ∷ 8 # (2 ∷ 1 ∷ []) ∷ 5 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 4 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ 2 # (16 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 1 # (17 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                    if n ≡ᵇ 936 then 1 # (3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 937 then 1 # (3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 938 then 4 # (1 ∷ []) ∷ 2 # (5 ∷ []) ∷ [] else
                    if n ≡ᵇ 939 then 4 # (5 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 940 then 8 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 960 then 0 # (6 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 1059 then
                if n <ᵇ 1010 then
                  if n <ᵇ 985 then
                    if n ≡ᵇ 962 then 3 # (2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 963 then 4 # (6 ∷ []) ∷ 1 # (10 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 3 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 964 then 7 # (6 ∷ []) ∷ 4 # (13 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 5 ∷ []) ∷ 3 # (14 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 4 ∷ []) ∷ 0 # (14 ∷ 7 ∷ []) ∷ 1 # (16 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 4 ∷ []) ∷ 1 # (18 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 3 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 984 then 0 # (7 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 985 then 4 # (1 ∷ []) ∷ 3 # (2 ∷ []) ∷ 2 # (5 ∷ []) ∷ 0 # (8 ∷ []) ∷ [] else
                    if n ≡ᵇ 987 then 5 # (5 ∷ 1 ∷ []) ∷ 4 # (7 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 988 then 9 # (3 ∷ 1 ∷ []) ∷ 8 # (5 ∷ 1 ∷ []) ∷ 5 # (11 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (11 ∷ 4 ∷ []) ∷ 5 # (13 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 1 # (15 ∷ 5 ∷ []) ∷ 0 # (15 ∷ 5 ∷ 2 ∷ []) ∷ 2 # (19 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1008 then 0 # (8 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1033 then
                    if n ≡ᵇ 1010 then 5 # (3 ∷ []) ∷ 3 # (4 ∷ 1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                    if n ≡ᵇ 1011 then 7 # ([]) ∷ 6 # (1 ∷ []) ∷ 5 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ 2 ∷ []) ∷ 5 # (7 ∷ []) ∷ 2 # (8 ∷ 4 ∷ []) ∷ 3 # (9 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 1012 then 6 # (6 ∷ 3 ∷ []) ∷ 7 # (8 ∷ []) ∷ 3 # (11 ∷ 5 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 1 ∷ []) ∷ 3 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 6 ∷ []) ∷ 0 # (14 ∷ 6 ∷ 3 ∷ []) ∷ 4 # (15 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 6 ∷ []) ∷ 3 # (16 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 4 ∷ []) ∷ 0 # (16 ∷ 7 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ 2 # (20 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 1 # (21 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032 then 0 # (9 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1033 then 3 # (3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1034 then 3 # (5 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1035 then 7 # (1 ∷ []) ∷ 5 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 2 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1036 then 8 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (7 ∷ 2 ∷ []) ∷ 5 # (12 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (12 ∷ 5 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 3 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 6 ∷ []) ∷ 0 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 1056 then 0 # (10 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1128 then
                  if n <ᵇ 1084 then
                    if n ≡ᵇ 1059 then 6 # (2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1060 then 9 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (8 ∷ 2 ∷ []) ∷ 4 # (12 ∷ 6 ∷ []) ∷ 2 # (14 ∷ 7 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ []) ∷ 0 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 6 ∷ []) ∷ 1 # (16 ∷ 6 ∷ 1 ∷ []) ∷ 0 # (16 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (16 ∷ 7 ∷ []) ∷ 4 # (17 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 1 # (18 ∷ 5 ∷ []) ∷ 0 # (18 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 6 ∷ []) ∷ 2 # (20 ∷ 2 ∷ []) ∷ 1 # (20 ∷ 3 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 2 # (22 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 1080 then 0 # (11 ∷ []) ∷ [] else
                    if n ≡ᵇ 1083 then 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1084 then 8 # (9 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ []) ∷ 7 # (11 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 1 ∷ []) ∷ 5 # (17 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 2 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 1104 then 0 # (12 ∷ []) ∷ [] else
                    if n ≡ᵇ 1107 then 6 # (4 ∷ 1 ∷ []) ∷ 6 # (5 ∷ []) ∷ [] else
                    if n ≡ᵇ 1108 then 6 # (8 ∷ 4 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ []) ∷ 6 # (10 ∷ 3 ∷ []) ∷ 7 # (12 ∷ []) ∷ 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 5 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 7 ∷ 1 ∷ []) ∷ 5 # (18 ∷ 1 ∷ []) ∷ 3 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 6 ∷ []) ∷ 0 # (18 ∷ 6 ∷ 3 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 4 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ 2 # (22 ∷ 2 ∷ []) ∷ 2 # (23 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ 1 # (25 ∷ []) ∷ 0 # (25 ∷ 2 ∷ []) ∷ 0 # (27 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1152 then
                    if n ≡ᵇ 1128 then 0 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 1129 then 5 # (5 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1130 then 3 # (7 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1132 then 6 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 7 # (13 ∷ []) ∷ 5 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 6 ∷ []) ∷ 0 # (19 ∷ 6 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 2 # (23 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1152 then 0 # (14 ∷ []) ∷ [] else
                    if n ≡ᵇ 1153 then 5 # (6 ∷ 1 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 1156 then 8 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 6 # (10 ∷ 5 ∷ []) ∷ 7 # (14 ∷ []) ∷ 5 # (16 ∷ 5 ∷ []) ∷ 2 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (18 ∷ 4 ∷ []) ∷ 2 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ 0 # (19 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 5 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 4 # (22 ∷ []) ∷ 1 # (22 ∷ 5 ∷ []) ∷ 3 # (23 ∷ []) ∷ 2 # (23 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 1 # (26 ∷ 1 ∷ []) ∷ 0 # (26 ∷ 3 ∷ []) ∷ 0 # (29 ∷ []) ∷ [] else
                    if n ≡ᵇ 1176 then 0 # (15 ∷ []) ∷ [] else
                    if n ≡ᵇ 1177 then 5 # (7 ∷ 1 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ [] else
                    []
          else
            if n <ᵇ 1756 then
              if n <ᵇ 1369 then
                if n <ᵇ 1272 then
                  if n <ᵇ 1225 then
                    if n ≡ᵇ 1180 then 8 # (13 ∷ 1 ∷ []) ∷ 7 # (15 ∷ []) ∷ 3 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 7 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ 0 # (27 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1200 then 0 # (16 ∷ []) ∷ [] else
                    if n ≡ᵇ 1203 then 6 # (8 ∷ 1 ∷ []) ∷ 6 # (9 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 1 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 1224 then 0 # (17 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1225 then 5 # (9 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1226 then 6 # (5 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1227 then 6 # (9 ∷ 1 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1248 then 0 # (18 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1323 then
                    if n ≡ᵇ 1272 then 0 # (19 ∷ []) ∷ [] else
                    if n ≡ᵇ 1296 then 0 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 1320 then 0 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 1321 then 8 # (5 ∷ 1 ∷ []) ∷ 5 # (13 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1323 then 9 # (9 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1344 then 0 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 1345 then 8 # (6 ∷ 1 ∷ []) ∷ 6 # (6 ∷ 3 ∷ []) ∷ 3 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 1 # (21 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1368 then 0 # (23 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1513 then
                  if n <ᵇ 1440 then
                    if n ≡ᵇ 1369 then 8 # (7 ∷ 1 ∷ []) ∷ 6 # (7 ∷ 3 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1392 then 0 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 1416 then 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 1417 then 8 # (9 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1440 then 0 # (26 ∷ []) ∷ [] else
                    if n ≡ᵇ 1464 then 0 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 1488 then 0 # (28 ∷ []) ∷ [] else
                    if n ≡ᵇ 1512 then 0 # (29 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1732 then
                    if n ≡ᵇ 1513 then 8 # (13 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1536 then 0 # (30 ∷ []) ∷ [] else
                    if n ≡ᵇ 1730 then 5 # ([]) ∷ [] else
                    if n ≡ᵇ 1731 then 5 # (3 ∷ 1 ∷ []) ∷ 5 # (4 ∷ []) ∷ 4 # (5 ∷ []) ∷ 2 # (6 ∷ 3 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (12 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1732 then 8 # (4 ∷ []) ∷ 6 # (4 ∷ 2 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (11 ∷ 2 ∷ []) ∷ 5 # (12 ∷ []) ∷ 1 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 0 # (16 ∷ 4 ∷ []) ∷ 2 # (17 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (18 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1752 then 1 # (4 ∷ []) ∷ [] else
                    if n ≡ᵇ 1753 then 1 # (5 ∷ []) ∷ [] else
                    if n ≡ᵇ 1754 then 5 # (1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1755 then 5 # (5 ∷ []) ∷ 2 # (7 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 1900 then
                if n <ᵇ 1827 then
                  if n <ᵇ 1802 then
                    if n ≡ᵇ 1756 then 8 # (5 ∷ []) ∷ 6 # (5 ∷ 2 ∷ []) ∷ 5 # (13 ∷ []) ∷ 1 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (17 ∷ 4 ∷ []) ∷ 1 # (19 ∷ []) ∷ 0 # (19 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1778 then 5 # (2 ∷ []) ∷ 4 # (3 ∷ []) ∷ 2 # (7 ∷ []) ∷ 1 # (8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1779 then 5 # (5 ∷ 1 ∷ []) ∷ 5 # (6 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                    if n ≡ᵇ 1780 then 9 # (3 ∷ 1 ∷ []) ∷ 9 # (4 ∷ []) ∷ 8 # (5 ∷ 1 ∷ []) ∷ 6 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (6 ∷ 2 ∷ []) ∷ 6 # (7 ∷ 1 ∷ []) ∷ 6 # (8 ∷ []) ∷ 4 # (10 ∷ 5 ∷ []) ∷ 5 # (11 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (11 ∷ 4 ∷ []) ∷ 4 # (12 ∷ 3 ∷ []) ∷ 5 # (13 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 2 # (13 ∷ 6 ∷ []) ∷ 1 # (15 ∷ 5 ∷ []) ∷ 0 # (15 ∷ 5 ∷ 2 ∷ []) ∷ 3 # (16 ∷ []) ∷ 2 # (16 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 1 # (20 ∷ []) ∷ 0 # (22 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1802 then 5 # (3 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                    if n ≡ᵇ 1803 then 5 # (7 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 1804 then 9 # (5 ∷ []) ∷ 6 # (7 ∷ 2 ∷ []) ∷ 6 # (9 ∷ []) ∷ 4 # (11 ∷ 5 ∷ []) ∷ 4 # (13 ∷ 3 ∷ []) ∷ 3 # (17 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ 2 # (19 ∷ 1 ∷ []) ∷ 1 # (21 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 1826 then 3 # (4 ∷ 2 ∷ []) ∷ 3 # (5 ∷ 1 ∷ []) ∷ 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (7 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ 2 # (8 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 2 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1852 then
                    if n ≡ᵇ 1827 then 8 # ([]) ∷ 5 # (7 ∷ 1 ∷ []) ∷ 5 # (8 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ 1 # (14 ∷ []) ∷ [] else
                    if n ≡ᵇ 1828 then 6 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 8 # (7 ∷ 1 ∷ []) ∷ 8 # (8 ∷ []) ∷ 5 # (12 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (12 ∷ 5 ∷ []) ∷ 2 # (12 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 5 # (14 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 6 ∷ []) ∷ 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 7 ∷ []) ∷ 3 # (18 ∷ []) ∷ 2 # (18 ∷ 3 ∷ []) ∷ 0 # (18 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ 1 # (22 ∷ []) ∷ 0 # (22 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1850 then 3 # (5 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1851 then 8 # (1 ∷ []) ∷ 6 # (3 ∷ []) ∷ 5 # (9 ∷ []) ∷ 1 # (15 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1852 then 6 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 8 # (9 ∷ []) ∷ 2 # (13 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 2 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 3 # (19 ∷ []) ∷ 2 # (19 ∷ 3 ∷ []) ∷ 0 # (19 ∷ 6 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 1 # (23 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 1874 then 5 # (4 ∷ 2 ∷ []) ∷ 4 # (5 ∷ 2 ∷ []) ∷ 2 # (8 ∷ 3 ∷ []) ∷ 0 # (10 ∷ 4 ∷ []) ∷ 2 # (11 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                    if n ≡ᵇ 1875 then 8 # (2 ∷ []) ∷ 7 # (3 ∷ []) ∷ 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ 5 # (10 ∷ []) ∷ 4 # (11 ∷ []) ∷ 2 # (15 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                    if n ≡ᵇ 1876 then 9 # (6 ∷ 2 ∷ []) ∷ 8 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 9 # (7 ∷ 1 ∷ []) ∷ 8 # (9 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ []) ∷ 7 # (11 ∷ []) ∷ 6 # (12 ∷ []) ∷ 5 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 1 ∷ []) ∷ 5 # (17 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ 4 # (18 ∷ 1 ∷ []) ∷ 3 # (18 ∷ 2 ∷ []) ∷ 2 # (18 ∷ 5 ∷ []) ∷ 0 # (18 ∷ 8 ∷ []) ∷ 2 # (19 ∷ 4 ∷ []) ∷ 3 # (20 ∷ []) ∷ 1 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (22 ∷ 1 ∷ []) ∷ 2 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 1899 then 8 # (3 ∷ []) ∷ 5 # (11 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1972 then
                  if n <ᵇ 1947 then
                    if n ≡ᵇ 1900 then 9 # (7 ∷ 2 ∷ []) ∷ 7 # (9 ∷ 3 ∷ []) ∷ 6 # (13 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 6 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 0 # (19 ∷ 8 ∷ []) ∷ 3 # (21 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1923 then 6 # (4 ∷ 2 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (11 ∷ 2 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 0 # (18 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1924 then 8 # (12 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 4 # (20 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 2 ∷ []) ∷ 2 # (20 ∷ 5 ∷ []) ∷ 1 # (20 ∷ 6 ∷ []) ∷ 0 # (20 ∷ 8 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 1 # (22 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (24 ∷ 4 ∷ []) ∷ 1 # (26 ∷ []) ∷ [] else
                    if n ≡ᵇ 1946 then 5 # (6 ∷ 3 ∷ []) ∷ 3 # (11 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1947 then 6 # (5 ∷ 2 ∷ []) ∷ 6 # (6 ∷ 1 ∷ []) ∷ 3 # (10 ∷ 5 ∷ []) ∷ 5 # (12 ∷ 1 ∷ []) ∷ 5 # (13 ∷ []) ∷ 1 # (14 ∷ 5 ∷ []) ∷ 2 # (17 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1948 then 8 # (13 ∷ []) ∷ 1 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ 1 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 1970 then 8 # (2 ∷ []) ∷ 7 # (3 ∷ []) ∷ 6 # (4 ∷ []) ∷ 5 # (10 ∷ []) ∷ 4 # (11 ∷ []) ∷ 2 # (15 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                    if n ≡ᵇ 1971 then 6 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (6 ∷ 2 ∷ []) ∷ 6 # (7 ∷ 1 ∷ []) ∷ 4 # (12 ∷ 3 ∷ []) ∷ 3 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ []) ∷ 2 # (16 ∷ 3 ∷ []) ∷ 1 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 1 ∷ []) ∷ 2 # (19 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 2043 then
                    if n ≡ᵇ 1972 then 8 # (13 ∷ 1 ∷ []) ∷ 8 # (14 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 0 # (20 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 6 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 4 # (22 ∷ 1 ∷ []) ∷ 3 # (22 ∷ 2 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 1 # (22 ∷ 6 ∷ []) ∷ 0 # (22 ∷ 8 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ 0 # (26 ∷ 4 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ 1 # (28 ∷ []) ∷ [] else
                    if n ≡ᵇ 1994 then 8 # (3 ∷ []) ∷ 6 # (5 ∷ []) ∷ 5 # (11 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 2019 then 9 # (5 ∷ 1 ∷ []) ∷ 8 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 9 # (6 ∷ []) ∷ 8 # (7 ∷ 1 ∷ []) ∷ 7 # (7 ∷ 2 ∷ []) ∷ 6 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (8 ∷ 2 ∷ []) ∷ 6 # (9 ∷ 1 ∷ []) ∷ 3 # (12 ∷ 5 ∷ 1 ∷ []) ∷ 5 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 6 ∷ []) ∷ 4 # (16 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 5 ∷ []) ∷ 3 # (18 ∷ []) ∷ 1 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ 0 # (22 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 2042 then 6 # (6 ∷ 1 ∷ []) ∷ 3 # (10 ∷ 5 ∷ []) ∷ 5 # (12 ∷ 1 ∷ []) ∷ 5 # (13 ∷ []) ∷ 1 # (14 ∷ 5 ∷ []) ∷ 2 # (17 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 2043 then 6 # (9 ∷ 2 ∷ []) ∷ 6 # (11 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 2067 then 9 # (7 ∷ 1 ∷ []) ∷ 8 # (9 ∷ 1 ∷ []) ∷ 6 # (10 ∷ 2 ∷ []) ∷ 4 # (14 ∷ 5 ∷ []) ∷ 3 # (14 ∷ 5 ∷ 1 ∷ []) ∷ 4 # (16 ∷ 3 ∷ []) ∷ 2 # (16 ∷ 7 ∷ []) ∷ 0 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 1 ∷ []) ∷ 4 # (17 ∷ 2 ∷ []) ∷ 2 # (17 ∷ 6 ∷ []) ∷ 0 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 4 # (18 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 5 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (22 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 2090 then 6 # (7 ∷ 2 ∷ []) ∷ 4 # (13 ∷ 3 ∷ []) ∷ 3 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ 2 # (19 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2139 then 6 # (12 ∷ 3 ∷ []) ∷ 6 # (13 ∷ 2 ∷ []) ∷ 4 # (17 ∷ 5 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 2592 then 1 # (6 ∷ []) ∷ [] else
                    []
        else
          if n <ᵇ 3460 then
            if n <ᵇ 2810 then
              if n <ᵇ 2692 then
                if n <ᵇ 2643 then
                  if n <ᵇ 2618 then
                    if n ≡ᵇ 2593 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2594 then 5 # (2 ∷ 1 ∷ []) ∷ 4 # (4 ∷ []) ∷ 2 # (7 ∷ 1 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 1 # (9 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                    if n ≡ᵇ 2616 then 1 # (7 ∷ []) ∷ [] else
                    if n ≡ᵇ 2617 then 1 # (7 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 2618 then 5 # (3 ∷ 1 ∷ []) ∷ 4 # (5 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 2640 then 1 # (8 ∷ []) ∷ [] else
                    if n ≡ᵇ 2641 then 1 # (8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2642 then 3 # (5 ∷ 2 ∷ []) ∷ 3 # (6 ∷ 1 ∷ []) ∷ 1 # (10 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 2688 then
                    if n ≡ᵇ 2643 then 8 # (1 ∷ []) ∷ 6 # (3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 1 # (15 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 2644 then 9 # (6 ∷ 1 ∷ []) ∷ 6 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (8 ∷ 3 ∷ []) ∷ 8 # (9 ∷ []) ∷ 6 # (9 ∷ 2 ∷ []) ∷ 6 # (10 ∷ 1 ∷ []) ∷ 5 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 2 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 3 # (18 ∷ 1 ∷ []) ∷ 3 # (19 ∷ []) ∷ 2 # (19 ∷ 3 ∷ []) ∷ 0 # (19 ∷ 6 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 1 # (23 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 2664 then 1 # (9 ∷ []) ∷ [] else
                    if n ≡ᵇ 2665 then 1 # (9 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 2688 then 1 # (10 ∷ []) ∷ [] else
                    if n ≡ᵇ 2689 then 1 # (10 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2690 then 3 # (6 ∷ 3 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 2691 then 9 # (1 ∷ []) ∷ 5 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 4 ∷ []) ∷ 5 # (10 ∷ 1 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ 2 # (16 ∷ []) ∷ 1 # (16 ∷ 1 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 2740 then
                  if n <ᵇ 2716 then
                    if n ≡ᵇ 2692 then 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 8 # (10 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (16 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 2 ∷ []) ∷ 1 # (18 ∷ 7 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ 3 # (21 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 6 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ 1 # (24 ∷ 1 ∷ []) ∷ 0 # (24 ∷ 3 ∷ []) ∷ 1 # (25 ∷ []) ∷ 0 # (25 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 2712 then 1 # (11 ∷ []) ∷ [] else
                    if n ≡ᵇ 2713 then 1 # (11 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2715 then 6 # (5 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 5 # (11 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 2716 then 8 # (11 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 2736 then 1 # (12 ∷ []) ∷ [] else
                    if n ≡ᵇ 2737 then 1 # (12 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2739 then 6 # (5 ∷ 2 ∷ []) ∷ 6 # (6 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 2 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 2784 then
                    if n ≡ᵇ 2740 then 9 # (8 ∷ 3 ∷ []) ∷ 9 # (11 ∷ []) ∷ 8 # (13 ∷ []) ∷ 6 # (13 ∷ 2 ∷ []) ∷ 6 # (14 ∷ 1 ∷ []) ∷ 4 # (17 ∷ 5 ∷ []) ∷ 1 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 3 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 3 # (22 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ 1 # (26 ∷ 1 ∷ []) ∷ 1 # (27 ∷ []) ∷ 0 # (27 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 2760 then 1 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 2761 then 3 # (9 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2762 then 3 # (9 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 2784 then 1 # (14 ∷ []) ∷ [] else
                    if n ≡ᵇ 2785 then 1 # (14 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2787 then 6 # (6 ∷ 3 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 2808 then 1 # (15 ∷ []) ∷ [] else
                    if n ≡ᵇ 2809 then 1 # (15 ∷ 1 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 2954 then
                if n <ᵇ 2880 then
                  if n <ᵇ 2835 then
                    if n ≡ᵇ 2810 then 6 # (5 ∷ 1 ∷ []) ∷ 6 # (6 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 5 # (11 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 2811 then 6 # (7 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 2832 then 1 # (16 ∷ []) ∷ [] else
                    if n ≡ᵇ 2833 then 1 # (16 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 2835 then 6 # (8 ∷ 3 ∷ []) ∷ 6 # (11 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 2856 then 1 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 2857 then 5 # (9 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 2858 then 8 # (5 ∷ 1 ∷ []) ∷ 6 # (7 ∷ 1 ∷ []) ∷ 5 # (13 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 2905 then
                    if n ≡ᵇ 2880 then 1 # (18 ∷ []) ∷ [] else
                    if n ≡ᵇ 2881 then 1 # (18 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2883 then 6 # (10 ∷ 3 ∷ []) ∷ 6 # (12 ∷ 1 ∷ []) ∷ 6 # (13 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ 0 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 2904 then 1 # (19 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 2905 then 1 # (19 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2928 then 1 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 2929 then 1 # (20 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 2952 then 1 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 2953 then 5 # (13 ∷ 3 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 3048 then
                  if n <ᵇ 3000 then
                    if n ≡ᵇ 2954 then 6 # (9 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 2955 then 6 # (13 ∷ 3 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 2976 then 1 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 2977 then 1 # (22 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 3000 then 1 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 3001 then 1 # (23 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 3024 then 1 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 3025 then 1 # (24 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 3096 then
                    if n ≡ᵇ 3048 then 1 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 3049 then 1 # (25 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 3072 then 1 # (26 ∷ []) ∷ [] else
                    if n ≡ᵇ 3073 then 1 # (26 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 3096 then 1 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 3097 then 1 # (27 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 3120 then 1 # (28 ∷ []) ∷ [] else
                    if n ≡ᵇ 3458 then 3 # (8 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                    if n ≡ᵇ 3459 then 9 # ([]) ∷ [] else
                    []
          else
            if n <ᵇ 4323 then
              if n <ᵇ 3626 then
                if n <ᵇ 3532 then
                  if n <ᵇ 3506 then
                    if n ≡ᵇ 3460 then 9 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 8 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 9 # (8 ∷ []) ∷ 7 # (8 ∷ 3 ∷ []) ∷ 7 # (11 ∷ []) ∷ 6 # (12 ∷ []) ∷ 5 # (12 ∷ 6 ∷ []) ∷ 5 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 3 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 7 ∷ []) ∷ 1 # (17 ∷ 6 ∷ 1 ∷ []) ∷ 4 # (18 ∷ 1 ∷ []) ∷ 3 # (18 ∷ 2 ∷ []) ∷ 2 # (18 ∷ 5 ∷ []) ∷ 1 # (18 ∷ 6 ∷ []) ∷ 0 # (18 ∷ 8 ∷ []) ∷ 2 # (19 ∷ 4 ∷ []) ∷ 1 # (19 ∷ 5 ∷ []) ∷ 2 # (20 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 2 # (22 ∷ 1 ∷ []) ∷ 0 # (22 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 3482 then 3 # (9 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 3483 then 9 # (1 ∷ []) ∷ [] else
                    if n ≡ᵇ 3484 then 9 # (9 ∷ []) ∷ 6 # (13 ∷ []) ∷ 5 # (13 ∷ 6 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 0 # (19 ∷ 8 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 3506 then 3 # (10 ∷ []) ∷ [] else
                    if n ≡ᵇ 3507 then 9 # (2 ∷ []) ∷ 8 # (3 ∷ 1 ∷ []) ∷ 6 # (5 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 3508 then 9 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 9 # (7 ∷ 3 ∷ []) ∷ 9 # (10 ∷ []) ∷ 7 # (10 ∷ 3 ∷ []) ∷ 8 # (11 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 6 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 1 ∷ []) ∷ 3 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 7 ∷ []) ∷ 1 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 3 # (22 ∷ []) ∷ 2 # (22 ∷ 3 ∷ []) ∷ 2 # (24 ∷ 1 ∷ []) ∷ 2 # (25 ∷ []) ∷ 1 # (26 ∷ []) ∷ [] else
                    if n ≡ᵇ 3531 then 9 # (3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 3578 then
                    if n ≡ᵇ 3532 then 9 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 9 # (11 ∷ []) ∷ 7 # (11 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 6 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ 1 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 3 # (23 ∷ []) ∷ 2 # (23 ∷ 3 ∷ []) ∷ 2 # (25 ∷ 1 ∷ []) ∷ 1 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 3554 then 3 # (12 ∷ []) ∷ [] else
                    if n ≡ᵇ 3555 then 6 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (6 ∷ 2 ∷ []) ∷ 6 # (7 ∷ 1 ∷ []) ∷ 6 # (8 ∷ []) ∷ 4 # (12 ∷ 3 ∷ []) ∷ 3 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ []) ∷ 3 # (16 ∷ []) ∷ 2 # (16 ∷ 3 ∷ []) ∷ 1 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 1 ∷ []) ∷ 2 # (19 ∷ []) ∷ 0 # (19 ∷ 3 ∷ []) ∷ 1 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 3556 then 9 # (12 ∷ []) ∷ 5 # (14 ∷ 7 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 6 ∷ 1 ∷ []) ∷ 4 # (22 ∷ 1 ∷ []) ∷ 3 # (22 ∷ 2 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 0 # (22 ∷ 8 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (26 ∷ 1 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 3578 then 3 # (12 ∷ 1 ∷ []) ∷ 3 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 3579 then 6 # (9 ∷ []) ∷ 3 # (17 ∷ []) ∷ 1 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 3602 then 3 # (14 ∷ []) ∷ [] else
                    if n ≡ᵇ 3603 then 9 # (6 ∷ []) ∷ 3 # (17 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 3722 then
                  if n <ᵇ 3674 then
                    if n ≡ᵇ 3626 then 3 # (15 ∷ []) ∷ [] else
                    if n ≡ᵇ 3627 then 6 # (11 ∷ []) ∷ 3 # (19 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 3650 then 3 # (16 ∷ []) ∷ [] else
                    if n ≡ᵇ 3651 then 9 # (7 ∷ 1 ∷ []) ∷ 8 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (8 ∷ 4 ∷ []) ∷ 5 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 4 ∷ []) ∷ 4 # (14 ∷ 5 ∷ []) ∷ 2 # (14 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ 5 # (18 ∷ []) ∷ 1 # (18 ∷ 6 ∷ []) ∷ 4 # (19 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 4 ∷ []) ∷ 1 # (19 ∷ 5 ∷ []) ∷ 2 # (20 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 4 ∷ []) ∷ 2 # (21 ∷ 2 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 2 # (22 ∷ 1 ∷ []) ∷ 0 # (22 ∷ 4 ∷ []) ∷ 2 # (23 ∷ []) ∷ 1 # (23 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 3674 then 3 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 3675 then 6 # (9 ∷ 4 ∷ []) ∷ 5 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 4 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 2 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (19 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 4 ∷ []) ∷ 2 # (23 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 3698 then 3 # (18 ∷ []) ∷ [] else
                    if n ≡ᵇ 3699 then 6 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 6 # (10 ∷ 4 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (16 ∷ 5 ∷ []) ∷ 1 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 3 ∷ []) ∷ 5 # (19 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 4 # (20 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 5 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 1 # (22 ∷ 4 ∷ []) ∷ 2 # (23 ∷ 2 ∷ []) ∷ 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 3770 then
                    if n ≡ᵇ 3722 then 3 # (19 ∷ []) ∷ [] else
                    if n ≡ᵇ 3723 then 6 # (11 ∷ 4 ∷ []) ∷ 4 # (17 ∷ 5 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 1 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 3746 then 3 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 3747 then 9 # (8 ∷ 3 ∷ 1 ∷ []) ∷ 9 # (8 ∷ 4 ∷ []) ∷ 9 # (9 ∷ 3 ∷ []) ∷ 8 # (10 ∷ 4 ∷ []) ∷ 6 # (10 ∷ 5 ∷ 1 ∷ []) ∷ 8 # (13 ∷ 1 ∷ []) ∷ 6 # (13 ∷ 3 ∷ []) ∷ 5 # (14 ∷ 5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 7 ∷ []) ∷ 5 # (16 ∷ 6 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 2 # (18 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (19 ∷ 4 ∷ []) ∷ 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 8 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 8 ∷ []) ∷ 5 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 3 ∷ []) ∷ 2 # (21 ∷ 6 ∷ []) ∷ 1 # (21 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 5 # (22 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 1 # (22 ∷ 6 ∷ []) ∷ 0 # (22 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (22 ∷ 8 ∷ []) ∷ 4 # (23 ∷ []) ∷ 2 # (23 ∷ 4 ∷ []) ∷ 1 # (23 ∷ 5 ∷ []) ∷ 0 # (23 ∷ 7 ∷ []) ∷ 3 # (24 ∷ []) ∷ 2 # (25 ∷ 2 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 3770 then 3 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 3794 then 3 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 3818 then 3 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 3842 then 3 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 4322 then 3 # (10 ∷ 1 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 5209 then
                if n <ᵇ 4394 then
                  if n <ᵇ 4348 then
                    if n ≡ᵇ 4323 then 9 # (2 ∷ 1 ∷ []) ∷ 7 # (6 ∷ []) ∷ 4 # (13 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 5 ∷ []) ∷ 3 # (14 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 4 ∷ []) ∷ 0 # (14 ∷ 7 ∷ []) ∷ 1 # (16 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 4 ∷ []) ∷ 1 # (18 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 3 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 4324 then 9 # (10 ∷ 1 ∷ []) ∷ 6 # (14 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 7 ∷ []) ∷ 4 # (17 ∷ 5 ∷ []) ∷ 3 # (20 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 4344 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 4347 then 8 # (5 ∷ 1 ∷ []) ∷ 5 # (11 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (11 ∷ 4 ∷ []) ∷ 5 # (13 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 1 # (15 ∷ 5 ∷ []) ∷ 0 # (15 ∷ 5 ∷ 2 ∷ []) ∷ 2 # (19 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 4348 then 9 # (9 ∷ 3 ∷ []) ∷ 9 # (11 ∷ 1 ∷ []) ∷ 8 # (13 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 7 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 4371 then 9 # (4 ∷ 1 ∷ []) ∷ 9 # (5 ∷ []) ∷ 6 # (6 ∷ 3 ∷ []) ∷ 7 # (8 ∷ []) ∷ 6 # (9 ∷ []) ∷ 3 # (11 ∷ 5 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 1 ∷ []) ∷ 3 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 6 ∷ []) ∷ 0 # (14 ∷ 6 ∷ 3 ∷ []) ∷ 4 # (15 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 6 ∷ []) ∷ 3 # (16 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 4 ∷ []) ∷ 0 # (16 ∷ 7 ∷ []) ∷ 3 # (17 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ 2 # (20 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 4392 then 3 # (11 ∷ []) ∷ [] else
                    if n ≡ᵇ 4393 then 3 # (11 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 4467 then
                    if n ≡ᵇ 4394 then 3 # (13 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 4395 then 9 # (5 ∷ 1 ∷ []) ∷ 8 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (7 ∷ 2 ∷ []) ∷ 5 # (12 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (12 ∷ 5 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 3 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 6 ∷ []) ∷ 0 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 4419 then 6 # (8 ∷ 3 ∷ []) ∷ 6 # (9 ∷ 2 ∷ []) ∷ 6 # (10 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 4443 then 9 # (7 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 4467 then 6 # (9 ∷ 4 ∷ []) ∷ 6 # (12 ∷ 1 ∷ []) ∷ 6 # (13 ∷ []) ∷ 5 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 4 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 2 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (19 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 3 # (21 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 4 ∷ []) ∷ 2 # (23 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 4491 then 9 # (9 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 4515 then 6 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 6 # (10 ∷ 5 ∷ []) ∷ 5 # (16 ∷ 5 ∷ []) ∷ 2 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 5 # (20 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 1 # (22 ∷ 5 ∷ []) ∷ 3 # (23 ∷ []) ∷ 2 # (23 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 2 # (25 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 4539 then 3 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (19 ∷ 4 ∷ []) ∷ 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 3 # (21 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ 4 # (23 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 5187 then 9 # (4 ∷ 2 ∷ []) ∷ 8 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 8 # (7 ∷ 1 ∷ []) ∷ 8 # (8 ∷ []) ∷ 4 # (12 ∷ 5 ∷ []) ∷ 2 # (12 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 5 # (14 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 6 ∷ []) ∷ 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 7 ∷ []) ∷ 3 # (18 ∷ []) ∷ 2 # (18 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 3 ∷ []) ∷ 2 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ 1 # (22 ∷ []) ∷ 0 # (22 ∷ 2 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 6049 then
                  if n <ᵇ 5259 then
                    if n ≡ᵇ 5209 then 3 # (12 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 5210 then 3 # (12 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 6 ∷ []) ∷ 1 # (16 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 5211 then 9 # (5 ∷ 2 ∷ []) ∷ 6 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 8 # (9 ∷ []) ∷ 5 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 2 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 3 # (19 ∷ []) ∷ 2 # (19 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 1 # (23 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 5235 then 9 # (7 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ []) ∷ 6 # (12 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ 3 # (20 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 5259 then 6 # (13 ∷ []) ∷ 3 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 5283 then 9 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (10 ∷ 4 ∷ []) ∷ 7 # (11 ∷ 2 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 6 # (12 ∷ 2 ∷ []) ∷ 5 # (15 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 3 ∷ []) ∷ 5 # (19 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 4 # (21 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 4 ∷ []) ∷ 1 # (22 ∷ 4 ∷ []) ∷ 0 # (22 ∷ 6 ∷ []) ∷ 2 # (25 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ 0 # (26 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 5307 then 6 # (11 ∷ 4 ∷ []) ∷ 6 # (13 ∷ 2 ∷ []) ∷ 1 # (23 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 0 # (27 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 5331 then 9 # (8 ∷ 3 ∷ 1 ∷ []) ∷ 9 # (9 ∷ 3 ∷ []) ∷ 9 # (11 ∷ 1 ∷ []) ∷ 8 # (11 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (12 ∷ 3 ∷ []) ∷ 8 # (13 ∷ 1 ∷ []) ∷ 7 # (13 ∷ 2 ∷ []) ∷ 6 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (14 ∷ 2 ∷ []) ∷ 3 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (19 ∷ 4 ∷ []) ∷ 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 3 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 7 ∷ []) ∷ 3 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 6 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 3 # (22 ∷ 2 ∷ []) ∷ 0 # (22 ∷ 8 ∷ []) ∷ 4 # (23 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 4 ∷ []) ∷ 1 # (24 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ 2 # (26 ∷ 1 ∷ []) ∷ 0 # (27 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 6074 then
                    if n ≡ᵇ 6049 then 3 # (14 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 6050 then 3 # (14 ∷ 3 ∷ []) ∷ 0 # (16 ∷ 7 ∷ []) ∷ 0 # (17 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 6051 then 9 # (6 ∷ 3 ∷ []) ∷ 6 # (8 ∷ 4 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ []) ∷ 8 # (10 ∷ 1 ∷ []) ∷ 6 # (10 ∷ 3 ∷ []) ∷ 7 # (12 ∷ []) ∷ 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (16 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 2 ∷ []) ∷ 1 # (17 ∷ 7 ∷ 1 ∷ []) ∷ 5 # (18 ∷ 1 ∷ []) ∷ 3 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 6 ∷ []) ∷ 0 # (18 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 7 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 2 # (20 ∷ 4 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ 3 # (21 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 2 # (22 ∷ 2 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ 2 # (23 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ 1 # (24 ∷ 1 ∷ []) ∷ 0 # (24 ∷ 3 ∷ []) ∷ 0 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 6073 then 3 # (15 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 6074 then 3 # (15 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 6075 then 9 # (7 ∷ 3 ∷ []) ∷ 6 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 8 # (11 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 7 # (13 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (17 ∷ 3 ∷ []) ∷ 5 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 6 ∷ []) ∷ 0 # (19 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 2 # (21 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 2 # (23 ∷ 2 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 6097 then 3 # (16 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 6098 then 3 # (16 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 6099 then 6 # (11 ∷ 4 ∷ []) ∷ 6 # (13 ∷ 2 ∷ []) ∷ 6 # (14 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 3 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ 3 # (22 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 1 # (26 ∷ 1 ∷ []) ∷ 0 # (27 ∷ 2 ∷ []) ∷ [] else
                    []
      else
        if n <ᵇ 30432 then
          if n <ᵇ 29714 then
            if n <ᵇ 29547 then
              if n <ᵇ 29473 then
                if n <ᵇ 6194 then
                  if n <ᵇ 6146 then
                    if n ≡ᵇ 6121 then 3 # (17 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 6122 then 3 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 6123 then 9 # (9 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 6145 then 3 # (18 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 6146 then 3 # (18 ∷ 3 ∷ []) ∷ 0 # (18 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 6169 then 3 # (19 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 6170 then 3 # (19 ∷ 3 ∷ []) ∷ 0 # (19 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 6193 then 3 # (20 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 6265 then
                    if n ≡ᵇ 6194 then 3 # (20 ∷ 3 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 6217 then 3 # (21 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 6218 then 3 # (21 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 6241 then 3 # (22 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 6265 then 3 # (23 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 6915 then 6 # (16 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ 1 # (28 ∷ []) ∷ [] else
                    if n ≡ᵇ 7800 then 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 2 ∷ []) ∷ 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (19 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 29472 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 29500 then
                  if n <ᵇ 29496 then
                    if n ≡ᵇ 29473 then 4 # ([]) ∷ 3 # (1 ∷ []) ∷ [] else
                    if n ≡ᵇ 29474 then 2 # (4 ∷ 2 ∷ []) ∷ 0 # (7 ∷ 2 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                    if n ≡ᵇ 29475 then 4 # (4 ∷ 2 ∷ []) ∷ 1 # (8 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29476 then 7 # (4 ∷ 2 ∷ []) ∷ 3 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (12 ∷ 6 ∷ []) ∷ 1 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 1 ∷ []) ∷ 0 # (17 ∷ 4 ∷ []) ∷ 1 # (19 ∷ []) ∷ 0 # (19 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29496 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29497 then 4 # (1 ∷ []) ∷ [] else
                    if n ≡ᵇ 29498 then 2 # (5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29499 then 4 # (5 ∷ 2 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 29523 then
                    if n ≡ᵇ 29500 then 7 # (5 ∷ 2 ∷ []) ∷ 3 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 29520 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29521 then 3 # (2 ∷ 1 ∷ []) ∷ 2 # (6 ∷ []) ∷ 1 # (7 ∷ []) ∷ [] else
                    if n ≡ᵇ 29522 then 2 # (6 ∷ 2 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 1 # (9 ∷ []) ∷ 0 # (9 ∷ 2 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29523 then 4 # (6 ∷ 2 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29524 then 7 # (6 ∷ 2 ∷ []) ∷ 3 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 6 ∷ []) ∷ 1 # (18 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29544 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29545 then 2 # (7 ∷ []) ∷ [] else
                    if n ≡ᵇ 29546 then 2 # (7 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 29640 then
                if n <ᵇ 29593 then
                  if n <ᵇ 29570 then
                    if n ≡ᵇ 29547 then 4 # (7 ∷ 2 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29548 then 7 # (7 ∷ 2 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 3 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29568 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29569 then 5 # (3 ∷ []) ∷ 3 # (4 ∷ 1 ∷ []) ∷ 2 # (8 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29570 then 2 # (8 ∷ 2 ∷ []) ∷ 1 # (8 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                    if n ≡ᵇ 29571 then 5 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 2 ∷ []) ∷ 5 # (9 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 29572 then 7 # (8 ∷ 2 ∷ []) ∷ 2 # (14 ∷ 7 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ []) ∷ 0 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 6 ∷ []) ∷ 1 # (16 ∷ 7 ∷ []) ∷ 4 # (17 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 1 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 3 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29592 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 29616 then
                    if n ≡ᵇ 29593 then 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 29594 then 2 # (9 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29595 then 6 # (3 ∷ 1 ∷ []) ∷ 5 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 3 ∷ []) ∷ 3 # (9 ∷ 3 ∷ []) ∷ 4 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 5 ∷ []) ∷ 4 # (11 ∷ []) ∷ 1 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 1 ∷ []) ∷ 2 # (15 ∷ []) ∷ [] else
                    if n ≡ᵇ 29596 then 8 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 7 # (8 ∷ 3 ∷ []) ∷ 5 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (14 ∷ 5 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 1 ∷ []) ∷ 3 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 7 ∷ []) ∷ 0 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ 2 # (20 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 2 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 2 # (22 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29616 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29617 then 2 # (10 ∷ []) ∷ [] else
                    if n ≡ᵇ 29618 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 2 # (10 ∷ 2 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 29619 then 5 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 3 ∷ []) ∷ 4 # (10 ∷ 2 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 1 # (16 ∷ 1 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 2 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                    if n ≡ᵇ 29620 then 7 # (10 ∷ 2 ∷ []) ∷ 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 6 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 6 ∷ []) ∷ 1 # (22 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ 1 # (24 ∷ 1 ∷ []) ∷ 0 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 2 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 29667 then
                  if n <ᵇ 29644 then
                    if n ≡ᵇ 29640 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29641 then 2 # (11 ∷ []) ∷ [] else
                    if n ≡ᵇ 29642 then 2 # (11 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29643 then 5 # (9 ∷ 3 ∷ []) ∷ 4 # (11 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29644 then 7 # (11 ∷ 2 ∷ []) ∷ 3 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 6 ∷ []) ∷ 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29664 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29665 then 2 # (12 ∷ []) ∷ [] else
                    if n ≡ᵇ 29666 then 2 # (12 ∷ 2 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 29690 then
                    if n ≡ᵇ 29667 then 6 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 3 ∷ []) ∷ 2 # (18 ∷ []) ∷ [] else
                    if n ≡ᵇ 29668 then 7 # (12 ∷ 2 ∷ []) ∷ 2 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 8 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ 4 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ 1 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 6 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 2 # (25 ∷ 1 ∷ []) ∷ 0 # (27 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29688 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29689 then 3 # (7 ∷ 3 ∷ []) ∷ 2 # (13 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29690 then 2 # (13 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29691 then 6 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 2 ∷ []) ∷ 2 # (19 ∷ []) ∷ [] else
                    if n ≡ᵇ 29692 then 7 # (13 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 8 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 3 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 6 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29712 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29713 then 2 # (14 ∷ []) ∷ [] else
                    []
          else
            if n <ᵇ 29928 then
              if n <ᵇ 29810 then
                if n <ᵇ 29762 then
                  if n <ᵇ 29738 then
                    if n ≡ᵇ 29714 then 2 # (14 ∷ 2 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29715 then 6 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (13 ∷ 3 ∷ []) ∷ 3 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ 2 # (18 ∷ 2 ∷ []) ∷ 1 # (18 ∷ 3 ∷ []) ∷ 2 # (19 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 1 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 29736 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29737 then 2 # (15 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29738 then 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29739 then 6 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 2 # (19 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29760 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29761 then 2 # (16 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 29786 then
                    if n ≡ᵇ 29762 then 2 # (16 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29763 then 4 # (16 ∷ 2 ∷ []) ∷ 3 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 6 ∷ []) ∷ 0 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 29784 then 0 # (17 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29785 then 6 # (5 ∷ 1 ∷ []) ∷ 2 # (17 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29786 then 3 # (13 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29787 then 3 # (14 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (17 ∷ 2 ∷ []) ∷ 2 # (17 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 29808 then 0 # (18 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29809 then 2 # (18 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 29858 then
                  if n <ᵇ 29834 then
                    if n ≡ᵇ 29810 then 2 # (18 ∷ 2 ∷ []) ∷ 1 # (18 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29811 then 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 2 ∷ []) ∷ 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (18 ∷ 2 ∷ []) ∷ 3 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 6 ∷ []) ∷ 0 # (18 ∷ 9 ∷ []) ∷ 4 # (19 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 29832 then 0 # (19 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29833 then 2 # (19 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29834 then 2 # (19 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29835 then 6 # (11 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 29856 then 0 # (20 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29857 then 2 # (20 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 29882 then
                    if n ≡ᵇ 29858 then 2 # (20 ∷ 2 ∷ []) ∷ 1 # (20 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29859 then 4 # (20 ∷ 2 ∷ []) ∷ 3 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 6 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 29880 then 0 # (21 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29881 then 2 # (21 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29882 then 2 # (21 ∷ 2 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29883 then 6 # (9 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (17 ∷ 4 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 2 # (23 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 29904 then 0 # (22 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29905 then 2 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 29906 then 2 # (22 ∷ 2 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 30339 then
                if n <ᵇ 29978 then
                  if n <ᵇ 29953 then
                    if n ≡ᵇ 29928 then 0 # (23 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29929 then 2 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 29930 then 2 # (23 ∷ 2 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29952 then 0 # (24 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 29953 then 2 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 29954 then 2 # (24 ∷ 2 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 29976 then 0 # (25 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 29977 then 2 # (25 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 30025 then
                    if n ≡ᵇ 29978 then 2 # (25 ∷ 2 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30000 then 0 # (26 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 30001 then 2 # (26 ∷ []) ∷ [] else
                    if n ≡ᵇ 30024 then 0 # (27 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30025 then 2 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 30048 then 0 # (28 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 30336 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30337 then 2 # (6 ∷ 1 ∷ []) ∷ 1 # (8 ∷ []) ∷ [] else
                    if n ≡ᵇ 30338 then 2 # (6 ∷ 3 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (12 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 30385 then
                  if n <ᵇ 30362 then
                    if n ≡ᵇ 30339 then 4 # (6 ∷ 3 ∷ []) ∷ 1 # (14 ∷ []) ∷ [] else
                    if n ≡ᵇ 30340 then 7 # (6 ∷ 3 ∷ []) ∷ 3 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 7 ∷ []) ∷ 1 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 30360 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30361 then 2 # (7 ∷ 1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30362 then 2 # (7 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 30363 then 4 # (7 ∷ 3 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                    if n ≡ᵇ 30364 then 7 # (7 ∷ 3 ∷ []) ∷ 3 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ []) ∷ 1 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 30384 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 30408 then
                    if n ≡ᵇ 30385 then 2 # (8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30386 then 2 # (8 ∷ 3 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                    if n ≡ᵇ 30387 then 6 # (3 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 3 ∷ []) ∷ 4 # (11 ∷ []) ∷ 1 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (15 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                    if n ≡ᵇ 30388 then 7 # (8 ∷ 3 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 1 ∷ []) ∷ 3 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 7 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (24 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30408 then 1 # (7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30409 then 2 # (9 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30410 then 2 # (9 ∷ 3 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 30411 then 4 # (9 ∷ 3 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 30412 then 7 # (9 ∷ 3 ∷ []) ∷ 1 # (15 ∷ 6 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (25 ∷ []) ∷ [] else
                    []
        else
          if n <ᵇ 31203 then
            if n <ᵇ 30602 then
              if n <ᵇ 30505 then
                if n <ᵇ 30459 then
                  if n <ᵇ 30436 then
                    if n ≡ᵇ 30432 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30433 then 2 # (10 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30434 then 2 # (10 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30435 then 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 5 # (10 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30436 then 7 # (10 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 1 ∷ []) ∷ 3 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 7 ∷ []) ∷ 1 # (22 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (26 ∷ []) ∷ [] else
                    if n ≡ᵇ 30456 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30457 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30458 then 3 # (11 ∷ []) ∷ 2 # (11 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 30482 then
                    if n ≡ᵇ 30459 then 5 # (11 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30460 then 7 # (11 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 30480 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30481 then 2 # (12 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30482 then 2 # (12 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30483 then 4 # (12 ∷ 3 ∷ []) ∷ 3 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ []) ∷ 1 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 30484 then 7 # (12 ∷ 3 ∷ []) ∷ 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 8 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 3 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 7 ∷ []) ∷ 1 # (24 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (28 ∷ []) ∷ [] else
                    if n ≡ᵇ 30504 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 30553 then
                  if n <ᵇ 30529 then
                    if n ≡ᵇ 30505 then 3 # (11 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30506 then 2 # (13 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30507 then 4 # (13 ∷ 3 ∷ []) ∷ 3 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 30528 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30529 then 2 # (14 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30530 then 2 # (14 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30531 then 6 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 3 ∷ []) ∷ 2 # (20 ∷ 1 ∷ []) ∷ 2 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 30552 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 30577 then
                    if n ≡ᵇ 30553 then 2 # (15 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30554 then 2 # (15 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30555 then 6 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 3 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30576 then 0 # (16 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30577 then 2 # (16 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30578 then 2 # (16 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30579 then 4 # (16 ∷ 3 ∷ []) ∷ 3 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 30600 then 0 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30601 then 2 # (17 ∷ 1 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 30720 then
                if n <ᵇ 30650 then
                  if n <ᵇ 30626 then
                    if n ≡ᵇ 30602 then 2 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30603 then 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30624 then 0 # (18 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30625 then 2 # (18 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30626 then 2 # (18 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30627 then 4 # (18 ∷ 3 ∷ []) ∷ 3 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 30648 then 0 # (19 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30649 then 2 # (19 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 30674 then
                    if n ≡ᵇ 30650 then 2 # (19 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30651 then 4 # (19 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 30672 then 0 # (20 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30673 then 2 # (20 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30674 then 2 # (20 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30675 then 4 # (20 ∷ 3 ∷ []) ∷ 3 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 30696 then 0 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30697 then 2 # (21 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30698 then 2 # (21 ∷ 3 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 30770 then
                  if n <ᵇ 30745 then
                    if n ≡ᵇ 30720 then 0 # (22 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30721 then 2 # (22 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30722 then 2 # (22 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30744 then 0 # (23 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30745 then 2 # (23 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30746 then 2 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30768 then 0 # (24 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30769 then 2 # (24 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 30817 then
                    if n ≡ᵇ 30770 then 2 # (24 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30792 then 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 30793 then 2 # (25 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30816 then 0 # (26 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 30817 then 2 # (26 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 30840 then 0 # (27 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 31200 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31201 then 1 # (8 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31202 then 7 # ([]) ∷ 3 # (6 ∷ 3 ∷ []) ∷ 2 # (8 ∷ 4 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                    []
          else
            if n <ᵇ 31392 then
              if n <ᵇ 31276 then
                if n <ᵇ 31249 then
                  if n <ᵇ 31226 then
                    if n ≡ᵇ 31203 then 5 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 4 ∷ []) ∷ 4 # (9 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 1 # (17 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                    if n ≡ᵇ 31204 then 8 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (8 ∷ 4 ∷ 1 ∷ []) ∷ 9 # (9 ∷ []) ∷ 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ []) ∷ 6 # (10 ∷ 3 ∷ []) ∷ 6 # (13 ∷ []) ∷ 5 # (13 ∷ 6 ∷ []) ∷ 2 # (14 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (16 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 2 ∷ []) ∷ 5 # (18 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 7 ∷ []) ∷ 4 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 0 # (19 ∷ 8 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ 3 # (21 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 6 ∷ []) ∷ 1 # (22 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 1 ∷ []) ∷ 2 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 31224 then 1 # (8 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 31225 then 1 # (8 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 31226 then 7 # (1 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 2 # (13 ∷ []) ∷ [] else
                    if n ≡ᵇ 31227 then 4 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 31228 then 8 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (17 ∷ 3 ∷ []) ∷ 5 # (19 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 31248 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 31272 then
                    if n ≡ᵇ 31249 then 1 # (10 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31250 then 5 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 5 # (9 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 3 # (11 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ 2 # (14 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                    if n ≡ᵇ 31251 then 9 # (2 ∷ 1 ∷ []) ∷ 7 # (6 ∷ []) ∷ 5 # (10 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (13 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 5 ∷ []) ∷ 3 # (14 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 4 ∷ []) ∷ 0 # (14 ∷ 7 ∷ []) ∷ 1 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (16 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 1 ∷ []) ∷ 0 # (17 ∷ 4 ∷ []) ∷ 2 # (18 ∷ []) ∷ 1 # (18 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 3 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 31252 then 6 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 9 # (10 ∷ 1 ∷ []) ∷ 8 # (10 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (10 ∷ 5 ∷ []) ∷ 6 # (14 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 7 ∷ []) ∷ 5 # (16 ∷ 5 ∷ []) ∷ 2 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (17 ∷ 5 ∷ []) ∷ 5 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (18 ∷ 4 ∷ []) ∷ 2 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 5 # (20 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 4 # (22 ∷ []) ∷ 3 # (22 ∷ 1 ∷ []) ∷ 2 # (22 ∷ 4 ∷ []) ∷ 1 # (22 ∷ 5 ∷ []) ∷ 0 # (22 ∷ 7 ∷ []) ∷ 3 # (23 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ 2 # (26 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 31272 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31273 then 1 # (11 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31274 then 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ 4 # (11 ∷ []) ∷ 3 # (11 ∷ 1 ∷ []) ∷ 2 # (11 ∷ 4 ∷ []) ∷ 1 # (13 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 31275 then 8 # (5 ∷ 1 ∷ []) ∷ 4 # (11 ∷ 4 ∷ []) ∷ 5 # (13 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 1 # (15 ∷ 5 ∷ []) ∷ 0 # (15 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 3 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 31323 then
                  if n <ᵇ 31299 then
                    if n ≡ᵇ 31276 then 9 # (9 ∷ 3 ∷ []) ∷ 9 # (11 ∷ 1 ∷ []) ∷ 8 # (11 ∷ 2 ∷ 1 ∷ []) ∷ 8 # (13 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 7 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ 2 # (27 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31296 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31297 then 1 # (12 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31298 then 6 # (4 ∷ 1 ∷ []) ∷ 6 # (5 ∷ []) ∷ 4 # (12 ∷ []) ∷ 3 # (12 ∷ 1 ∷ []) ∷ 2 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 31299 then 9 # (4 ∷ 1 ∷ []) ∷ 8 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (6 ∷ 2 ∷ []) ∷ 4 # (11 ∷ 5 ∷ []) ∷ 5 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 3 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 6 ∷ []) ∷ 2 # (18 ∷ 2 ∷ []) ∷ 1 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 4 ∷ []) ∷ 2 # (20 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 31320 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31321 then 3 # (11 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31322 then 6 # (5 ∷ 1 ∷ []) ∷ 3 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 31347 then
                    if n ≡ᵇ 31323 then 9 # (5 ∷ 1 ∷ []) ∷ 8 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (7 ∷ 2 ∷ []) ∷ 5 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 3 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 6 ∷ []) ∷ 2 # (19 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (21 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 31344 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31345 then 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31346 then 4 # (14 ∷ []) ∷ 3 # (14 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 4 ∷ []) ∷ 0 # (14 ∷ 7 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 31347 then 6 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (16 ∷ 2 ∷ []) ∷ 3 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 6 ∷ []) ∷ 0 # (17 ∷ 8 ∷ []) ∷ 4 # (18 ∷ []) ∷ 3 # (18 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 4 ∷ []) ∷ 0 # (18 ∷ 7 ∷ []) ∷ 1 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 2 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 31368 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31369 then 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31370 then 4 # (15 ∷ []) ∷ 3 # (15 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 4 ∷ []) ∷ 0 # (15 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 31371 then 9 # (7 ∷ 1 ∷ []) ∷ 8 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 2 # (23 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 31489 then
                if n <ᵇ 31440 then
                  if n <ᵇ 31416 then
                    if n ≡ᵇ 31392 then 0 # (16 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31393 then 1 # (16 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31394 then 6 # (8 ∷ 1 ∷ []) ∷ 6 # (9 ∷ []) ∷ 4 # (16 ∷ []) ∷ 3 # (16 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 4 ∷ []) ∷ 0 # (16 ∷ 7 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 1 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 31395 then 6 # (8 ∷ 4 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 4 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 2 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (19 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 4 # (20 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 4 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ 3 # (21 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 4 ∷ []) ∷ 2 # (22 ∷ 2 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ 2 # (23 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 31416 then 0 # (17 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31417 then 1 # (17 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31418 then 3 # (12 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (16 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 5 ∷ []) ∷ 3 # (17 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31419 then 6 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 4 # (21 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 2 # (23 ∷ 2 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 31464 then
                    if n ≡ᵇ 31440 then 0 # (18 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31441 then 1 # (18 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31442 then 4 # (18 ∷ []) ∷ 3 # (18 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 4 ∷ []) ∷ 0 # (18 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 31443 then 4 # (18 ∷ 4 ∷ []) ∷ 2 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 31464 then 0 # (19 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31465 then 1 # (19 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31466 then 4 # (19 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 31467 then 4 # (19 ∷ 4 ∷ []) ∷ 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 31488 then 0 # (20 ∷ 4 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 31560 then
                  if n <ᵇ 31514 then
                    if n ≡ᵇ 31489 then 1 # (20 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31490 then 4 # (20 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 4 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 31512 then 0 # (21 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31513 then 1 # (21 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 31514 then 9 # (9 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 4 # (21 ∷ []) ∷ 2 # (21 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 31536 then 0 # (22 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31537 then 1 # (22 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31538 then 4 # (22 ∷ []) ∷ 3 # (22 ∷ 1 ∷ []) ∷ 2 # (22 ∷ 4 ∷ []) ∷ 0 # (22 ∷ 7 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 31585 then
                    if n ≡ᵇ 31560 then 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31561 then 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31562 then 4 # (23 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 31584 then 0 # (24 ∷ 4 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 31585 then 1 # (24 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31608 then 0 # (25 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 31609 then 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 31632 then 0 # (26 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 32064 then 1 # (10 ∷ 3 ∷ []) ∷ [] else
                    []
    else
      if n <ᵇ 89281 then
        if n <ᵇ 58970 then
          if n <ᵇ 33026 then
            if n <ᵇ 32257 then
              if n <ᵇ 32160 then
                if n <ᵇ 32112 then
                  if n <ᵇ 32088 then
                    if n ≡ᵇ 32065 then 1 # (10 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32066 then 4 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 5 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                    if n ≡ᵇ 32067 then 4 # (10 ∷ 5 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 0 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 32068 then 7 # (10 ∷ 5 ∷ []) ∷ 3 # (18 ∷ 5 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 7 ∷ 2 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 32088 then 1 # (11 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32089 then 2 # (11 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32090 then 5 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 3 ∷ []) ∷ 2 # (15 ∷ 1 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 32091 then 4 # (11 ∷ 5 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 32136 then
                    if n ≡ᵇ 32112 then 1 # (12 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32113 then 1 # (12 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32114 then 4 # (12 ∷ 1 ∷ []) ∷ 2 # (12 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 32115 then 4 # (12 ∷ 5 ∷ []) ∷ 0 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 32136 then 1 # (13 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32137 then 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32138 then 4 # (13 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 32139 then 5 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 32208 then
                  if n <ᵇ 32184 then
                    if n ≡ᵇ 32160 then 1 # (14 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32161 then 1 # (14 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32162 then 3 # (10 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 2 # (16 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 32163 then 4 # (14 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (24 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 32184 then 1 # (15 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32185 then 1 # (15 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32186 then 3 # (11 ∷ 5 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32187 then 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (25 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 32232 then
                    if n ≡ᵇ 32208 then 1 # (16 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32209 then 1 # (16 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32210 then 4 # (16 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 32211 then 4 # (16 ∷ 5 ∷ []) ∷ 1 # (16 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 32232 then 3 # (13 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32233 then 3 # (13 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32234 then 3 # (13 ∷ 5 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32235 then 4 # (17 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 32256 then 1 # (18 ∷ 3 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 32400 then
                if n <ᵇ 32306 then
                  if n <ᵇ 32281 then
                    if n ≡ᵇ 32257 then 1 # (18 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32258 then 4 # (18 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 32259 then 6 # (10 ∷ 5 ∷ 1 ∷ []) ∷ 4 # (22 ∷ 1 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 2 # (24 ∷ 3 ∷ []) ∷ 2 # (25 ∷ 2 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32280 then 1 # (19 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 32281 then 1 # (19 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32282 then 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 2 ∷ []) ∷ 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 32304 then 1 # (20 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32305 then 1 # (20 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 32352 then
                    if n ≡ᵇ 32306 then 4 # (20 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 32328 then 1 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32329 then 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32330 then 4 # (21 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 32352 then 1 # (22 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32353 then 1 # (22 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32354 then 4 # (22 ∷ 1 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 32376 then 1 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32377 then 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 32954 then
                  if n <ᵇ 32930 then
                    if n ≡ᵇ 32400 then 1 # (24 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32401 then 1 # (24 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32424 then 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 32928 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 32930 then 3 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32931 then 4 # (12 ∷ 6 ∷ []) ∷ 1 # (16 ∷ 6 ∷ 1 ∷ []) ∷ 0 # (16 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 5 ∷ []) ∷ 0 # (18 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 6 ∷ []) ∷ 1 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 3 ∷ []) ∷ 2 # (22 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 32952 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 32953 then 4 # (12 ∷ 1 ∷ []) ∷ 3 # (12 ∷ 2 ∷ []) ∷ 2 # (12 ∷ 5 ∷ []) ∷ 0 # (14 ∷ 6 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 32979 then
                    if n ≡ᵇ 32954 then 3 # (13 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 32955 then 9 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 8 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 7 # (8 ∷ 3 ∷ []) ∷ 8 # (9 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ []) ∷ 7 # (11 ∷ []) ∷ 5 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (14 ∷ 5 ∷ []) ∷ 3 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 7 ∷ []) ∷ 0 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 1 ∷ []) ∷ 0 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 7 ∷ []) ∷ 2 # (20 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 2 # (22 ∷ 1 ∷ []) ∷ 2 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 32976 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 32978 then 3 # (11 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 2 ∷ []) ∷ 3 # (16 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 32979 then 9 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (9 ∷ 3 ∷ []) ∷ 7 # (10 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 6 ∷ []) ∷ 4 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 0 # (19 ∷ 8 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 2 # (22 ∷ 2 ∷ []) ∷ 1 # (22 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (24 ∷ 1 ∷ []) ∷ 0 # (24 ∷ 3 ∷ []) ∷ 1 # (25 ∷ []) ∷ 0 # (25 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 33000 then 0 # (15 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 33002 then 3 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (17 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 33003 then 9 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (11 ∷ 2 ∷ []) ∷ 3 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 6 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 2 ∷ []) ∷ 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 33024 then 0 # (16 ∷ 6 ∷ []) ∷ [] else
                    []
          else
            if n <ᵇ 33913 then
              if n <ᵇ 33792 then
                if n <ᵇ 33098 then
                  if n <ᵇ 33051 then
                    if n ≡ᵇ 33026 then 3 # (16 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 33027 then 6 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (18 ∷ 4 ∷ []) ∷ 2 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ 4 # (19 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ 3 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (24 ∷ 2 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 2 # (26 ∷ []) ∷ [] else
                    if n ≡ᵇ 33048 then 0 # (17 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 33050 then 3 # (14 ∷ 5 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 33051 then 6 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (19 ∷ 4 ∷ []) ∷ 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 3 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 2 # (25 ∷ 2 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ 2 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 33072 then 0 # (18 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 33074 then 3 # (18 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 33096 then 0 # (19 ∷ 6 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 33146 then
                    if n ≡ᵇ 33098 then 3 # (19 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 33120 then 0 # (20 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 33122 then 3 # (20 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 33144 then 0 # (21 ∷ 6 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 33146 then 3 # (21 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 33168 then 0 # (22 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 33192 then 0 # (23 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 33216 then 0 # (24 ∷ 6 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 33840 then
                  if n <ᵇ 33816 then
                    if n ≡ᵇ 33792 then 0 # (14 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 33793 then 3 # (10 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 3 # (14 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 7 ∷ []) ∷ 2 # (16 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 33794 then 3 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (16 ∷ 1 ∷ []) ∷ 3 # (16 ∷ 2 ∷ []) ∷ 2 # (16 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 33795 then 9 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 7 # (10 ∷ 3 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 7 # (13 ∷ []) ∷ 5 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 1 ∷ []) ∷ 3 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 7 ∷ []) ∷ 5 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 6 ∷ []) ∷ 0 # (19 ∷ 6 ∷ 3 ∷ []) ∷ 4 # (20 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 2 ∷ []) ∷ 2 # (20 ∷ 5 ∷ []) ∷ 0 # (20 ∷ 8 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 2 # (22 ∷ 3 ∷ []) ∷ 1 # (22 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 2 ∷ []) ∷ 1 # (26 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 33816 then 0 # (15 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 33817 then 3 # (11 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 2 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 33818 then 3 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 3 # (17 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 33819 then 9 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 7 # (11 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 2 # (23 ∷ 3 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (27 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 33865 then
                    if n ≡ᵇ 33840 then 0 # (16 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 33841 then 4 # (16 ∷ 1 ∷ []) ∷ 3 # (16 ∷ 2 ∷ []) ∷ 2 # (16 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 33843 then 9 # (8 ∷ 3 ∷ 1 ∷ []) ∷ 9 # (11 ∷ 1 ∷ []) ∷ 8 # (11 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (12 ∷ 3 ∷ []) ∷ 7 # (13 ∷ 2 ∷ []) ∷ 5 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (19 ∷ 4 ∷ []) ∷ 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 3 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 7 ∷ []) ∷ 3 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 6 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 2 # (24 ∷ 3 ∷ []) ∷ 1 # (24 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (27 ∷ []) ∷ 1 # (28 ∷ []) ∷ [] else
                    if n ≡ᵇ 33864 then 0 # (17 ∷ 7 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 33865 then 3 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (17 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 33866 then 3 # (15 ∷ 5 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 33888 then 0 # (18 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 33889 then 4 # (18 ∷ 1 ∷ []) ∷ 3 # (18 ∷ 2 ∷ []) ∷ 2 # (18 ∷ 5 ∷ []) ∷ 0 # (18 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 33912 then 0 # (19 ∷ 7 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 34752 then
                if n <ᵇ 34656 then
                  if n <ᵇ 33961 then
                    if n ≡ᵇ 33913 then 4 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 0 # (19 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 33936 then 0 # (20 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 33937 then 4 # (20 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 2 ∷ []) ∷ 2 # (20 ∷ 5 ∷ []) ∷ 0 # (20 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 33960 then 0 # (21 ∷ 7 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 33961 then 4 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 33984 then 0 # (22 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 33985 then 4 # (22 ∷ 1 ∷ []) ∷ 3 # (22 ∷ 2 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 0 # (22 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 34008 then 0 # (23 ∷ 7 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 34682 then
                    if n ≡ᵇ 34656 then 0 # (16 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 34658 then 5 # (16 ∷ 3 ∷ []) ∷ 3 # (16 ∷ 4 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 34680 then 0 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 34681 then 3 # (16 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 34682 then 3 # (16 ∷ 5 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 34704 then 0 # (18 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 34706 then 5 # (18 ∷ 3 ∷ []) ∷ 3 # (18 ∷ 4 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 34728 then 0 # (19 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 34730 then 5 # (19 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 4 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 35568 then
                  if n <ᵇ 35521 then
                    if n ≡ᵇ 34752 then 0 # (20 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 34776 then 0 # (21 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 34800 then 0 # (22 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 35520 then 0 # (18 ∷ 9 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 35521 then 3 # (18 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 35522 then 3 # (18 ∷ 5 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 35544 then 0 # (19 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 35545 then 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 58946 then
                    if n ≡ᵇ 35568 then 0 # (20 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 35569 then 3 # (20 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 35592 then 0 # (21 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 36384 then 0 # (20 ∷ 10 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 58946 then 8 # ([]) ∷ 1 # (14 ∷ []) ∷ [] else
                    if n ≡ᵇ 58947 then 5 # (8 ∷ 4 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 3 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 5 ∷ 2 ∷ []) ∷ 4 # (12 ∷ 1 ∷ []) ∷ 2 # (12 ∷ 5 ∷ []) ∷ 3 # (13 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 4 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 58948 then 8 # (8 ∷ 4 ∷ []) ∷ 5 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (16 ∷ 5 ∷ []) ∷ 2 # (16 ∷ 6 ∷ 3 ∷ []) ∷ 3 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 7 ∷ []) ∷ 1 # (18 ∷ 8 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 0 # (19 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 9 ∷ []) ∷ 0 # (20 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (20 ∷ 8 ∷ []) ∷ 0 # (21 ∷ 5 ∷ 2 ∷ []) ∷ 3 # (22 ∷ []) ∷ 2 # (22 ∷ 3 ∷ []) ∷ 1 # (22 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (22 ∷ 4 ∷ []) ∷ 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 58968 then 1 # (8 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 58969 then 1 # (9 ∷ 4 ∷ []) ∷ [] else
                    []
        else
          if n <ᵇ 60072 then
            if n <ᵇ 59835 then
              if n <ᵇ 59138 then
                if n <ᵇ 59042 then
                  if n <ᵇ 58995 then
                    if n ≡ᵇ 58970 then 8 # (1 ∷ []) ∷ 6 # (3 ∷ []) ∷ 1 # (15 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 58971 then 5 # (9 ∷ 4 ∷ []) ∷ 2 # (11 ∷ 5 ∷ 2 ∷ []) ∷ 4 # (13 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 4 ∷ []) ∷ 1 # (19 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 58972 then 8 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 8 # (9 ∷ 4 ∷ []) ∷ 2 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 0 # (21 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 3 # (23 ∷ []) ∷ 2 # (23 ∷ 3 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 4 ∷ []) ∷ 2 # (25 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 58994 then 8 # (2 ∷ []) ∷ 7 # (3 ∷ []) ∷ 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ 4 # (11 ∷ []) ∷ 3 # (11 ∷ 1 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 2 # (15 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 58995 then 5 # (10 ∷ 4 ∷ []) ∷ 5 # (13 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 1 # (15 ∷ 5 ∷ []) ∷ 1 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (16 ∷ 4 ∷ []) ∷ 1 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 1 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 58996 then 8 # (10 ∷ 4 ∷ []) ∷ 6 # (10 ∷ 5 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 4 # (22 ∷ 1 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 0 # (22 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (22 ∷ 8 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 5 ∷ []) ∷ 2 # (24 ∷ 3 ∷ []) ∷ 1 # (24 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (24 ∷ 4 ∷ []) ∷ 2 # (25 ∷ 2 ∷ []) ∷ 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 59018 then 8 # (3 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 59019 then 5 # (11 ∷ 4 ∷ []) ∷ 3 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 4 ∷ []) ∷ 1 # (21 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 59090 then
                    if n ≡ᵇ 59042 then 6 # (4 ∷ 2 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (11 ∷ 2 ∷ []) ∷ 5 # (12 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 0 # (18 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 59043 then 8 # (7 ∷ 1 ∷ []) ∷ 6 # (7 ∷ 3 ∷ []) ∷ 5 # (12 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (12 ∷ 4 ∷ []) ∷ 4 # (12 ∷ 5 ∷ []) ∷ 2 # (12 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 1 ∷ []) ∷ 1 # (16 ∷ 6 ∷ []) ∷ 1 # (18 ∷ 4 ∷ []) ∷ 0 # (18 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 3 ∷ []) ∷ 0 # (20 ∷ 4 ∷ []) ∷ 0 # (22 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 59066 then 6 # (5 ∷ 2 ∷ []) ∷ 6 # (6 ∷ 1 ∷ []) ∷ 3 # (10 ∷ 5 ∷ []) ∷ 5 # (12 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 5 ∷ []) ∷ 2 # (17 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 59067 then 5 # (13 ∷ 4 ∷ []) ∷ 2 # (13 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 6 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 59090 then 6 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (6 ∷ 2 ∷ []) ∷ 6 # (7 ∷ 1 ∷ []) ∷ 4 # (12 ∷ 3 ∷ []) ∷ 3 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ []) ∷ 5 # (14 ∷ []) ∷ 3 # (15 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 3 ∷ []) ∷ 1 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 1 ∷ []) ∷ 2 # (19 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 59091 then 5 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 4 ∷ []) ∷ 4 # (14 ∷ 5 ∷ []) ∷ 2 # (14 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ 1 # (18 ∷ 6 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 5 ∷ []) ∷ 0 # (19 ∷ 7 ∷ []) ∷ 1 # (20 ∷ 4 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 0 # (22 ∷ 4 ∷ []) ∷ 1 # (23 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 59114 then 5 # (15 ∷ []) ∷ [] else
                    if n ≡ᵇ 59115 then 5 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 4 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 2 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 1 # (21 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 59258 then
                  if n <ᵇ 59186 then
                    if n ≡ᵇ 59138 then 9 # (5 ∷ 1 ∷ []) ∷ 8 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 9 # (6 ∷ []) ∷ 8 # (7 ∷ 1 ∷ []) ∷ 7 # (7 ∷ 2 ∷ []) ∷ 6 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (8 ∷ 2 ∷ []) ∷ 6 # (9 ∷ 1 ∷ []) ∷ 3 # (12 ∷ 5 ∷ 1 ∷ []) ∷ 5 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 6 ∷ []) ∷ 5 # (16 ∷ []) ∷ 4 # (16 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 5 ∷ []) ∷ 3 # (18 ∷ []) ∷ 1 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ 0 # (22 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 59139 then 6 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 6 # (11 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (15 ∷ 4 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 0 # (19 ∷ 9 ∷ []) ∷ 5 # (20 ∷ []) ∷ 2 # (21 ∷ 4 ∷ []) ∷ 1 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 3 # (22 ∷ []) ∷ 2 # (22 ∷ 3 ∷ []) ∷ 0 # (22 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 59162 then 6 # (9 ∷ 2 ∷ []) ∷ 6 # (11 ∷ []) ∷ 5 # (17 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 59163 then 6 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 5 # (21 ∷ []) ∷ 3 # (23 ∷ []) ∷ 2 # (23 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 59186 then 9 # (7 ∷ 1 ∷ []) ∷ 8 # (9 ∷ 1 ∷ []) ∷ 6 # (10 ∷ 2 ∷ []) ∷ 4 # (14 ∷ 5 ∷ []) ∷ 3 # (14 ∷ 5 ∷ 1 ∷ []) ∷ 4 # (16 ∷ 3 ∷ []) ∷ 2 # (16 ∷ 7 ∷ []) ∷ 0 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 1 ∷ []) ∷ 4 # (17 ∷ 2 ∷ []) ∷ 2 # (17 ∷ 6 ∷ []) ∷ 0 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (18 ∷ []) ∷ 4 # (18 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 5 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (22 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 59187 then 6 # (10 ∷ 5 ∷ 1 ∷ []) ∷ 5 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (18 ∷ 4 ∷ []) ∷ 2 # (18 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 4 # (22 ∷ 1 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 0 # (22 ∷ 8 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 7 ∷ []) ∷ 2 # (24 ∷ 3 ∷ []) ∷ 2 # (25 ∷ 2 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 59210 then 5 # (19 ∷ []) ∷ [] else
                    if n ≡ᵇ 59234 then 5 # (20 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 59810 then
                    if n ≡ᵇ 59258 then 6 # (12 ∷ 3 ∷ []) ∷ 6 # (13 ∷ 2 ∷ []) ∷ 4 # (17 ∷ 5 ∷ []) ∷ 5 # (21 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 59282 then 5 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 59808 then 1 # (10 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 59809 then 1 # (10 ∷ 5 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 59810 then 9 # (1 ∷ []) ∷ 5 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 4 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ 2 # (16 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                    if n ≡ᵇ 59811 then 8 # (6 ∷ 1 ∷ []) ∷ 6 # (6 ∷ 3 ∷ []) ∷ 5 # (10 ∷ 5 ∷ []) ∷ 3 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 5 # (14 ∷ 1 ∷ []) ∷ 1 # (16 ∷ 5 ∷ []) ∷ 1 # (17 ∷ 4 ∷ []) ∷ 1 # (18 ∷ 3 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 59832 then 1 # (11 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 59833 then 1 # (11 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 59834 then 6 # (5 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 59952 then
                if n <ᵇ 59883 then
                  if n <ᵇ 59859 then
                    if n ≡ᵇ 59835 then 8 # (7 ∷ 1 ∷ []) ∷ 6 # (7 ∷ 3 ∷ []) ∷ 5 # (11 ∷ 5 ∷ []) ∷ 5 # (15 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 5 ∷ []) ∷ 1 # (19 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 59856 then 1 # (12 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 59857 then 1 # (12 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 59858 then 6 # (5 ∷ 2 ∷ []) ∷ 6 # (6 ∷ 1 ∷ []) ∷ 5 # (12 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 59859 then 5 # (12 ∷ 5 ∷ []) ∷ 2 # (13 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 6 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 59880 then 1 # (13 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 59881 then 1 # (13 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 59882 then 5 # (13 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 59907 then
                    if n ≡ᵇ 59883 then 8 # (9 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ []) ∷ 5 # (13 ∷ 5 ∷ []) ∷ 5 # (17 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 59904 then 1 # (14 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 59905 then 1 # (14 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 59906 then 6 # (6 ∷ 3 ∷ []) ∷ 5 # (14 ∷ 1 ∷ []) ∷ 3 # (16 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 59907 then 5 # (14 ∷ 5 ∷ []) ∷ 2 # (14 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 7 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 5 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 6 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ 1 # (24 ∷ 1 ∷ []) ∷ 0 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 59928 then 1 # (15 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 59929 then 1 # (15 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 59930 then 6 # (7 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 1 ∷ []) ∷ 3 # (17 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 59931 then 5 # (15 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 60000 then
                  if n <ᵇ 59976 then
                    if n ≡ᵇ 59952 then 1 # (16 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 59953 then 1 # (16 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 59954 then 6 # (8 ∷ 3 ∷ []) ∷ 6 # (11 ∷ []) ∷ 5 # (16 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 59955 then 5 # (16 ∷ 5 ∷ []) ∷ 2 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 59976 then 1 # (17 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 59977 then 1 # (17 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 59978 then 5 # (17 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 59979 then 5 # (17 ∷ 5 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 60025 then
                    if n ≡ᵇ 60000 then 1 # (18 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 60001 then 1 # (18 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 60002 then 6 # (10 ∷ 3 ∷ []) ∷ 6 # (12 ∷ 1 ∷ []) ∷ 6 # (13 ∷ []) ∷ 5 # (18 ∷ 1 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ 0 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 60024 then 1 # (19 ∷ 4 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 60025 then 1 # (19 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 60026 then 5 # (19 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 60048 then 1 # (20 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 60049 then 1 # (20 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 60050 then 5 # (20 ∷ 1 ∷ []) ∷ [] else
                    []
          else
            if n <ᵇ 88416 then
              if n <ᵇ 60770 then
                if n <ᵇ 60674 then
                  if n <ᵇ 60097 then
                    if n ≡ᵇ 60072 then 1 # (21 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 60073 then 1 # (21 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 60074 then 6 # (13 ∷ 3 ∷ []) ∷ 5 # (21 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 60096 then 1 # (22 ∷ 4 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 60097 then 1 # (22 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 60120 then 1 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 60121 then 1 # (23 ∷ 5 ∷ []) ∷ [] else
                    if n ≡ᵇ 60144 then 1 # (24 ∷ 4 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 60722 then
                    if n ≡ᵇ 60674 then 5 # (12 ∷ 2 ∷ []) ∷ 4 # (12 ∷ 3 ∷ []) ∷ 3 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ []) ∷ 1 # (14 ∷ 6 ∷ []) ∷ 1 # (16 ∷ 4 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 1 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 60675 then 8 # (9 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ []) ∷ 5 # (12 ∷ 6 ∷ []) ∷ 5 # (17 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 5 ∷ []) ∷ 1 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 0 # (22 ∷ 4 ∷ []) ∷ 2 # (23 ∷ []) ∷ 0 # (23 ∷ 3 ∷ []) ∷ 1 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 60698 then 3 # (13 ∷ 4 ∷ []) ∷ 1 # (17 ∷ 4 ∷ []) ∷ 1 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 60699 then 5 # (13 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ 1 # (25 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 60722 then 6 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 7 ∷ []) ∷ 4 # (16 ∷ 1 ∷ []) ∷ 3 # (16 ∷ 2 ∷ []) ∷ 2 # (16 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 8 ∷ []) ∷ 3 # (17 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 3 ∷ []) ∷ 2 # (20 ∷ 1 ∷ []) ∷ 2 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 60723 then 5 # (14 ∷ 6 ∷ []) ∷ 1 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 4 # (20 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 2 ∷ []) ∷ 2 # (20 ∷ 5 ∷ []) ∷ 0 # (20 ∷ 8 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 5 ∷ []) ∷ 1 # (22 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 2 # (24 ∷ 1 ∷ []) ∷ 2 # (25 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 60746 then 6 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 2 ∷ []) ∷ 3 # (17 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 8 ∷ []) ∷ 2 # (19 ∷ 3 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 60747 then 5 # (15 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (25 ∷ 1 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 61562 then
                  if n <ᵇ 60842 then
                    if n ≡ᵇ 60770 then 5 # (16 ∷ 2 ∷ []) ∷ 4 # (16 ∷ 3 ∷ []) ∷ 2 # (16 ∷ 7 ∷ []) ∷ 1 # (16 ∷ 8 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 60771 then 5 # (16 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 8 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 8 ∷ []) ∷ 1 # (21 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (22 ∷ 6 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 1 # (24 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (24 ∷ 4 ∷ []) ∷ 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 60794 then 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (17 ∷ 2 ∷ []) ∷ 1 # (17 ∷ 8 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 60818 then 5 # (18 ∷ 2 ∷ []) ∷ 4 # (18 ∷ 3 ∷ []) ∷ 2 # (18 ∷ 7 ∷ []) ∷ 1 # (18 ∷ 8 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 60842 then 5 # (19 ∷ 2 ∷ []) ∷ 4 # (19 ∷ 3 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 60866 then 5 # (20 ∷ 2 ∷ []) ∷ 4 # (20 ∷ 3 ∷ []) ∷ 2 # (20 ∷ 7 ∷ []) ∷ 1 # (20 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 61538 then 5 # (14 ∷ 3 ∷ []) ∷ 1 # (16 ∷ 7 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 3 # (18 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 61539 then 5 # (14 ∷ 7 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 3 # (22 ∷ 1 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ 1 # (26 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 61634 then
                    if n ≡ᵇ 61562 then 5 # (15 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 61563 then 8 # (13 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 7 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 61586 then 5 # (16 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 8 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 61610 then 5 # (17 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 61634 then 5 # (18 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 61658 then 5 # (19 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 62402 then 3 # (16 ∷ 4 ∷ 2 ∷ []) ∷ 3 # (16 ∷ 5 ∷ 1 ∷ []) ∷ 1 # (16 ∷ 6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 2 # (16 ∷ 8 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 8 ∷ 2 ∷ []) ∷ 3 # (19 ∷ 3 ∷ []) ∷ 0 # (19 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 9 ∷ []) ∷ 4 # (20 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 2 ∷ []) ∷ 2 # (20 ∷ 5 ∷ []) ∷ 0 # (20 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 62426 then 3 # (17 ∷ 4 ∷ 2 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 8 ∷ 2 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 62450 then 3 # (18 ∷ 4 ∷ 2 ∷ []) ∷ 3 # (18 ∷ 5 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (18 ∷ 7 ∷ 3 ∷ []) ∷ 2 # (18 ∷ 8 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 9 ∷ 2 ∷ []) ∷ 3 # (20 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 88513 then
                if n <ᵇ 88464 then
                  if n <ᵇ 88440 then
                    if n ≡ᵇ 88416 then 1 # (12 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 88417 then 1 # (12 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 88418 then 8 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 9 # (5 ∷ []) ∷ 7 # (6 ∷ 2 ∷ []) ∷ 6 # (6 ∷ 3 ∷ []) ∷ 7 # (8 ∷ []) ∷ 6 # (9 ∷ []) ∷ 4 # (11 ∷ 5 ∷ []) ∷ 3 # (11 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 1 ∷ []) ∷ 0 # (14 ∷ 6 ∷ 3 ∷ []) ∷ 4 # (15 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 6 ∷ []) ∷ 3 # (16 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 4 ∷ []) ∷ 0 # (16 ∷ 7 ∷ []) ∷ 3 # (17 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ 2 # (18 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 88419 then 5 # (12 ∷ 6 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (18 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 1 # (22 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ 2 # (24 ∷ []) ∷ 1 # (24 ∷ 1 ∷ []) ∷ 1 # (25 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 88440 then 1 # (13 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 88441 then 1 # (13 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 88442 then 5 # (12 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (12 ∷ 5 ∷ []) ∷ 0 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 1 ∷ []) ∷ 2 # (21 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 88443 then 5 # (13 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (25 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 88488 then
                    if n ≡ᵇ 88464 then 1 # (14 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 88465 then 1 # (14 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 88466 then 6 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (8 ∷ 3 ∷ []) ∷ 6 # (9 ∷ 2 ∷ []) ∷ 6 # (10 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (16 ∷ 2 ∷ []) ∷ 3 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 6 ∷ []) ∷ 3 # (17 ∷ 2 ∷ []) ∷ 4 # (18 ∷ []) ∷ 3 # (18 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 4 ∷ []) ∷ 0 # (18 ∷ 7 ∷ []) ∷ 1 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 88467 then 5 # (14 ∷ 6 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ 2 # (26 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 88488 then 1 # (15 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 88489 then 1 # (15 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 88490 then 8 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 2 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 88491 then 5 # (15 ∷ 6 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ 2 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 88512 then 1 # (16 ∷ 6 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 88584 then
                  if n <ᵇ 88538 then
                    if n ≡ᵇ 88513 then 1 # (16 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 88514 then 6 # (8 ∷ 4 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ []) ∷ 6 # (12 ∷ 1 ∷ []) ∷ 6 # (13 ∷ []) ∷ 5 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 0 # (19 ∷ 8 ∷ []) ∷ 4 # (20 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 4 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ 2 # (22 ∷ 2 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 88536 then 1 # (17 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 88537 then 1 # (17 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 88538 then 9 # (9 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 5 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (21 ∷ []) ∷ 2 # (21 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 2 # (23 ∷ 2 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 88560 then 1 # (18 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 88561 then 1 # (18 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 88562 then 6 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 6 # (10 ∷ 5 ∷ []) ∷ 5 # (16 ∷ 5 ∷ []) ∷ 2 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (18 ∷ 4 ∷ []) ∷ 2 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 5 # (20 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 1 # (22 ∷ 5 ∷ []) ∷ 3 # (23 ∷ []) ∷ 2 # (23 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 2 # (25 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 88609 then
                    if n ≡ᵇ 88584 then 1 # (19 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 88585 then 1 # (19 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 88586 then 3 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 4 # (23 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 88608 then 1 # (20 ∷ 6 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 88609 then 1 # (20 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 88632 then 1 # (21 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 88633 then 1 # (21 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 88656 then 1 # (22 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 89280 then 1 # (14 ∷ 7 ∷ []) ∷ [] else
                    []
      else
        if n <ᵇ 1003368 then
          if n <ᵇ 1002410 then
            if n <ᵇ 91032 then
              if n <ᵇ 89401 then
                if n <ᵇ 89330 then
                  if n <ᵇ 89305 then
                    if n ≡ᵇ 89281 then 1 # (14 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 89282 then 5 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (14 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 4 # (18 ∷ 1 ∷ []) ∷ 3 # (18 ∷ 2 ∷ []) ∷ 2 # (18 ∷ 5 ∷ []) ∷ 0 # (18 ∷ 8 ∷ []) ∷ 1 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 89283 then 8 # (13 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 7 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 4 # (22 ∷ 1 ∷ []) ∷ 3 # (22 ∷ 2 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 0 # (22 ∷ 8 ∷ []) ∷ 1 # (24 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ 2 # (26 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 89304 then 1 # (15 ∷ 7 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 89305 then 1 # (15 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 89306 then 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (19 ∷ 1 ∷ []) ∷ 3 # (19 ∷ 2 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 0 # (19 ∷ 8 ∷ []) ∷ 1 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 89328 then 1 # (16 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 89329 then 1 # (16 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 89376 then
                    if n ≡ᵇ 89330 then 5 # (16 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (16 ∷ 5 ∷ []) ∷ 1 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 4 # (20 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 2 ∷ []) ∷ 2 # (20 ∷ 5 ∷ []) ∷ 0 # (20 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 89352 then 1 # (17 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 89353 then 1 # (17 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 89354 then 8 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 2 # (25 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 89376 then 1 # (18 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 89377 then 1 # (18 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 89378 then 6 # (10 ∷ 5 ∷ 1 ∷ []) ∷ 5 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (22 ∷ 1 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 2 # (24 ∷ 3 ∷ []) ∷ 2 # (25 ∷ 2 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 89400 then 1 # (19 ∷ 7 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 90169 then
                  if n <ᵇ 90144 then
                    if n ≡ᵇ 89401 then 1 # (19 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 89424 then 1 # (20 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 89425 then 1 # (20 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 89448 then 1 # (21 ∷ 7 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 90144 then 1 # (16 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 90145 then 1 # (16 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 90146 then 5 # (16 ∷ 4 ∷ 1 ∷ []) ∷ 5 # (16 ∷ 5 ∷ []) ∷ 3 # (17 ∷ 4 ∷ 2 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 8 ∷ 2 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 90168 then 1 # (17 ∷ 8 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 90216 then
                    if n ≡ᵇ 90169 then 1 # (17 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 90170 then 5 # (16 ∷ 5 ∷ 1 ∷ []) ∷ 1 # (24 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 90192 then 1 # (18 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 90193 then 1 # (18 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 90216 then 1 # (19 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 90217 then 1 # (19 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 90240 then 1 # (20 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 91008 then 1 # (18 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 91009 then 1 # (18 ∷ 9 ∷ 1 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 1002313 then
                if n <ᵇ 1002265 then
                  if n <ᵇ 1002242 then
                    if n ≡ᵇ 91032 then 1 # (19 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 117890 then 3 # (16 ∷ 8 ∷ []) ∷ 1 # (19 ∷ 8 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 8 ∷ []) ∷ 1 # (21 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 1 # (22 ∷ 6 ∷ []) ∷ 1 # (24 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002240 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002241 then 7 # ([]) ∷ 3 # (6 ∷ 3 ∷ []) ∷ 2 # (12 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 1 # (13 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1002242 then 2 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002243 then 4 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 6 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 4 ∷ []) ∷ 0 # (15 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 6 ∷ []) ∷ 0 # (17 ∷ 4 ∷ []) ∷ 1 # (19 ∷ []) ∷ 0 # (19 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002244 then 7 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 8 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 7 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 3 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 6 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ 4 # (21 ∷ 1 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 0 # (21 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 1 # (23 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002264 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1002288 then
                    if n ≡ᵇ 1002265 then 7 # (1 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 2 # (13 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002266 then 2 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002267 then 4 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002268 then 7 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 3 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 6 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1002288 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002289 then 5 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 5 # (9 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 4 ∷ []) ∷ 3 # (11 ∷ []) ∷ 1 # (11 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 2 # (14 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002290 then 2 # (10 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 1 # (17 ∷ []) ∷ 0 # (17 ∷ 2 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002291 then 4 # (10 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (14 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 7 ∷ []) ∷ 0 # (17 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 6 ∷ []) ∷ 1 # (18 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002312 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1002361 then
                  if n <ᵇ 1002337 then
                    if n ≡ᵇ 1002313 then 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ 4 # (11 ∷ []) ∷ 3 # (11 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002314 then 2 # (11 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002315 then 4 # (11 ∷ 4 ∷ 2 ∷ []) ∷ 5 # (13 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (17 ∷ 5 ∷ []) ∷ 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 7 ∷ []) ∷ 1 # (19 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002336 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1002337 then 6 # (4 ∷ 1 ∷ []) ∷ 6 # (5 ∷ []) ∷ 4 # (12 ∷ []) ∷ 3 # (12 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002338 then 3 # (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 4 ∷ []) ∷ 0 # (14 ∷ 7 ∷ []) ∷ 2 # (16 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 3 ∷ []) ∷ 2 # (18 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002339 then 4 # (12 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 0 # (16 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 0 # (19 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (20 ∷ 3 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (22 ∷ 3 ∷ []) ∷ 1 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002360 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1002385 then
                    if n ≡ᵇ 1002361 then 6 # (5 ∷ 1 ∷ []) ∷ 3 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 4 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002362 then 3 # (13 ∷ 3 ∷ []) ∷ 2 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002363 then 4 # (13 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002384 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1002385 then 4 # (14 ∷ []) ∷ 3 # (14 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002386 then 2 # (14 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (14 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 7 ∷ []) ∷ 0 # (17 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002387 then 4 # (14 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 7 ∷ []) ∷ 0 # (18 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (20 ∷ 5 ∷ []) ∷ 0 # (20 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002408 then 0 # (15 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002409 then 4 # (15 ∷ []) ∷ 3 # (15 ∷ 1 ∷ []) ∷ [] else
                    []
          else
            if n <ᵇ 1003130 then
              if n <ᵇ 1002528 then
                if n <ᵇ 1002458 then
                  if n <ᵇ 1002434 then
                    if n ≡ᵇ 1002410 then 2 # (15 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002411 then 4 # (15 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 0 # (19 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002432 then 0 # (16 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002433 then 6 # (8 ∷ 1 ∷ []) ∷ 6 # (9 ∷ []) ∷ 4 # (16 ∷ []) ∷ 3 # (16 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 1 ∷ []) ∷ 1 # (21 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1002434 then 2 # (16 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002435 then 6 # (8 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (20 ∷ 2 ∷ []) ∷ 3 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 4 ∷ 2 ∷ []) ∷ 2 # (20 ∷ 6 ∷ []) ∷ 0 # (20 ∷ 7 ∷ 2 ∷ []) ∷ 2 # (22 ∷ 4 ∷ []) ∷ 0 # (22 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002456 then 0 # (17 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002457 then 3 # (12 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (16 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 5 ∷ []) ∷ 3 # (17 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 4 ∷ []) ∷ 0 # (17 ∷ 7 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1002482 then
                    if n ≡ᵇ 1002458 then 1 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002459 then 4 # (17 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002480 then 0 # (18 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002481 then 4 # (18 ∷ []) ∷ 3 # (18 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1002482 then 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 2 ∷ []) ∷ 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 2 # (18 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (18 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (18 ∷ 9 ∷ []) ∷ 4 # (19 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002504 then 0 # (19 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002505 then 4 # (19 ∷ []) ∷ 3 # (19 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002506 then 2 # (19 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 9 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1002600 then
                  if n <ᵇ 1002553 then
                    if n ≡ᵇ 1002528 then 0 # (20 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002529 then 4 # (20 ∷ []) ∷ 3 # (20 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002530 then 2 # (20 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (20 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002552 then 0 # (21 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1002553 then 9 # (9 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 4 # (21 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002554 then 2 # (21 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002576 then 0 # (22 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002577 then 4 # (22 ∷ []) ∷ 3 # (22 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1003105 then
                    if n ≡ᵇ 1002600 then 0 # (23 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002601 then 4 # (23 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1002624 then 0 # (24 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003104 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1003105 then 4 # (10 ∷ 1 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003106 then 2 # (10 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (14 ∷ 4 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003107 then 4 # (10 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (18 ∷ 4 ∷ []) ∷ 1 # (22 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003128 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003129 then 5 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 2 # (15 ∷ 1 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 1003227 then
                if n <ᵇ 1003178 then
                  if n <ᵇ 1003154 then
                    if n ≡ᵇ 1003130 then 2 # (11 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 4 ∷ []) ∷ 1 # (19 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003131 then 4 # (11 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (19 ∷ 4 ∷ []) ∷ 1 # (23 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003152 then 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003153 then 4 # (12 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1003154 then 2 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 4 ∷ []) ∷ 1 # (20 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003155 then 4 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (20 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 3 ∷ []) ∷ 1 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003176 then 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003177 then 4 # (13 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1003202 then
                    if n ≡ᵇ 1003178 then 2 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (17 ∷ 4 ∷ []) ∷ 1 # (21 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003179 then 4 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (21 ∷ 4 ∷ []) ∷ 1 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003200 then 0 # (14 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003201 then 3 # (10 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (13 ∷ 3 ∷ []) ∷ 2 # (14 ∷ 5 ∷ []) ∷ 2 # (16 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1003202 then 2 # (14 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003203 then 4 # (14 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (22 ∷ 4 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003224 then 0 # (15 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003225 then 4 # (15 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003226 then 2 # (15 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1003296 then
                  if n <ᵇ 1003251 then
                    if n ≡ᵇ 1003227 then 4 # (15 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003248 then 0 # (16 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003249 then 4 # (16 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003250 then 2 # (16 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1003251 then 4 # (16 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (24 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003272 then 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003273 then 4 # (17 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003274 then 2 # (17 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1003321 then
                    if n ≡ᵇ 1003296 then 0 # (18 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003297 then 4 # (18 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003298 then 2 # (18 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003320 then 0 # (19 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1003321 then 6 # (9 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (11 ∷ 2 ∷ []) ∷ 5 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 4 # (15 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 2 # (19 ∷ 5 ∷ []) ∷ 2 # (21 ∷ 3 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003322 then 2 # (19 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003344 then 0 # (20 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003345 then 4 # (20 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003346 then 2 # (20 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    []
        else
          if n <ᵇ 1005768 then
            if n <ᵇ 1004160 then
              if n <ᵇ 1004019 then
                if n <ᵇ 1003971 then
                  if n <ᵇ 1003416 then
                    if n ≡ᵇ 1003368 then 0 # (21 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003369 then 4 # (21 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003392 then 0 # (22 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003393 then 4 # (22 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1003416 then 0 # (23 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003968 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003969 then 3 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (12 ∷ 6 ∷ []) ∷ 1 # (13 ∷ 6 ∷ []) ∷ 1 # (15 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003970 then 2 # (12 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (14 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (15 ∷ 6 ∷ []) ∷ 0 # (15 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (17 ∷ 4 ∷ []) ∷ 0 # (17 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 6 ∷ []) ∷ 0 # (19 ∷ 4 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1003995 then
                    if n ≡ᵇ 1003971 then 4 # (12 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 8 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 8 ∷ 2 ∷ []) ∷ 1 # (18 ∷ 6 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 6 ∷ 3 ∷ []) ∷ 0 # (18 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (18 ∷ 9 ∷ []) ∷ 0 # (19 ∷ 6 ∷ 2 ∷ []) ∷ 1 # (22 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ 2 # (23 ∷ 1 ∷ []) ∷ 1 # (24 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003992 then 0 # (13 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003993 then 3 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 1003994 then 2 # (13 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1003995 then 9 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 9 # (9 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 7 # (11 ∷ 2 ∷ []) ∷ 6 # (11 ∷ 3 ∷ []) ∷ 5 # (13 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (17 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (17 ∷ 3 ∷ []) ∷ 5 # (19 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 4 ∷ []) ∷ 1 # (23 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 1 # (25 ∷ 1 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004016 then 0 # (14 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004017 then 3 # (11 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 6 ∷ []) ∷ 1 # (14 ∷ 7 ∷ []) ∷ 3 # (15 ∷ 2 ∷ []) ∷ 3 # (16 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004018 then 3 # (12 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 5 ∷ 2 ∷ []) ∷ 2 # (16 ∷ 6 ∷ []) ∷ 1 # (16 ∷ 7 ∷ []) ∷ 2 # (18 ∷ 4 ∷ []) ∷ 0 # (18 ∷ 7 ∷ []) ∷ 2 # (19 ∷ 3 ∷ []) ∷ 2 # (21 ∷ 1 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1004088 then
                  if n <ᵇ 1004043 then
                    if n ≡ᵇ 1004019 then 9 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 6 # (10 ∷ 5 ∷ []) ∷ 7 # (11 ∷ 3 ∷ []) ∷ 6 # (14 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (14 ∷ 7 ∷ []) ∷ 5 # (16 ∷ 5 ∷ []) ∷ 2 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (18 ∷ 4 ∷ []) ∷ 2 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 5 # (20 ∷ 1 ∷ []) ∷ 3 # (20 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 2 ∷ []) ∷ 2 # (21 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 4 # (22 ∷ []) ∷ 3 # (22 ∷ 1 ∷ []) ∷ 1 # (22 ∷ 5 ∷ []) ∷ 3 # (23 ∷ []) ∷ 1 # (23 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (23 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 2 # (25 ∷ 1 ∷ []) ∷ 1 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004040 then 0 # (15 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004041 then 3 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 6 ∷ []) ∷ 1 # (15 ∷ 7 ∷ []) ∷ 3 # (17 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004042 then 3 # (13 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 6 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ 2 # (19 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 7 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1004043 then 9 # (9 ∷ 3 ∷ []) ∷ 8 # (13 ∷ 1 ∷ []) ∷ 5 # (15 ∷ 4 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 5 # (15 ∷ 7 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 3 # (21 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 3 # (23 ∷ 1 ∷ []) ∷ 2 # (23 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 7 ∷ []) ∷ 1 # (27 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004064 then 0 # (16 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004065 then 3 # (16 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 6 ∷ []) ∷ 1 # (16 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004066 then 2 # (16 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 8 ∷ []) ∷ 0 # (17 ∷ 8 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 8 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ 0 # (21 ∷ 6 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1004113 then
                    if n ≡ᵇ 1004088 then 0 # (17 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004089 then 3 # (14 ∷ 5 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 6 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004090 then 1 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 2 # (17 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004112 then 0 # (18 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1004113 then 3 # (18 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 6 ∷ []) ∷ 1 # (18 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004114 then 2 # (18 ∷ 6 ∷ 2 ∷ []) ∷ 0 # (18 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ 0 # (18 ∷ 9 ∷ 2 ∷ []) ∷ 0 # (20 ∷ 9 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004136 then 0 # (19 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004137 then 3 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004138 then 3 # (15 ∷ 6 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 1004906 then
                if n <ᵇ 1004835 then
                  if n <ᵇ 1004208 then
                    if n ≡ᵇ 1004160 then 0 # (20 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004161 then 3 # (20 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (20 ∷ 6 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004184 then 0 # (21 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004185 then 3 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (21 ∷ 6 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1004208 then 0 # (22 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004832 then 0 # (14 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004833 then 3 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 7 ∷ []) ∷ 4 # (16 ∷ 1 ∷ []) ∷ 3 # (16 ∷ 2 ∷ []) ∷ 2 # (16 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004834 then 2 # (14 ∷ 7 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 4 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1004880 then
                    if n ≡ᵇ 1004835 then 9 # (8 ∷ 3 ∷ 1 ∷ []) ∷ 6 # (10 ∷ 5 ∷ 1 ∷ []) ∷ 9 # (11 ∷ 1 ∷ []) ∷ 8 # (11 ∷ 2 ∷ 1 ∷ []) ∷ 7 # (12 ∷ 3 ∷ []) ∷ 7 # (13 ∷ 2 ∷ []) ∷ 6 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 6 # (13 ∷ 3 ∷ []) ∷ 5 # (14 ∷ 5 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 5 # (18 ∷ 3 ∷ 1 ∷ []) ∷ 5 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (21 ∷ 1 ∷ []) ∷ 3 # (21 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (22 ∷ 5 ∷ []) ∷ 1 # (24 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (25 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (28 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004856 then 0 # (15 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004857 then 3 # (13 ∷ 5 ∷ 1 ∷ []) ∷ 3 # (15 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 7 ∷ []) ∷ 3 # (17 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004858 then 2 # (15 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 4 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1004880 then 0 # (16 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004881 then 2 # (16 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004882 then 2 # (16 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004904 then 1 # (15 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004905 then 1 # (15 ∷ 6 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1005000 then
                  if n <ᵇ 1004952 then
                    if n ≡ᵇ 1004906 then 2 # (17 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004928 then 0 # (18 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004929 then 2 # (18 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004930 then 2 # (18 ∷ 7 ∷ 2 ∷ []) ∷ 1 # (18 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1004952 then 0 # (19 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004953 then 2 # (19 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004976 then 0 # (20 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1004977 then 2 # (20 ∷ 7 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1005720 then
                    if n ≡ᵇ 1005000 then 0 # (21 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1005696 then 0 # (16 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1005697 then 5 # (16 ∷ 3 ∷ []) ∷ 3 # (16 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 8 ∷ []) ∷ 1 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1005698 then 2 # (16 ∷ 8 ∷ 2 ∷ []) ∷ 1 # (16 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1005720 then 0 # (17 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1005721 then 1 # (16 ∷ 6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1005722 then 2 # (17 ∷ 8 ∷ 2 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1005744 then 0 # (18 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1005745 then 5 # (18 ∷ 3 ∷ []) ∷ 3 # (18 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 8 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ [] else
                    []
          else
            if n <ᵇ 1031928 then
              if n <ᵇ 1031763 then
                if n <ᵇ 1031714 then
                  if n <ᵇ 1006561 then
                    if n ≡ᵇ 1005768 then 0 # (19 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1005769 then 5 # (19 ∷ 3 ∷ []) ∷ 3 # (19 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (19 ∷ 8 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 1005792 then 0 # (20 ∷ 8 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1006560 then 0 # (18 ∷ 9 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1006561 then 1 # (18 ∷ 6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (18 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1006584 then 0 # (19 ∷ 9 ∷ 2 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031712 then 0 # (12 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031713 then 2 # (12 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 6 ∷ []) ∷ 1 # (16 ∷ 4 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1031738 then
                    if n ≡ᵇ 1031714 then 2 # (12 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (16 ∷ 6 ∷ []) ∷ 1 # (18 ∷ 4 ∷ []) ∷ 0 # (18 ∷ 6 ∷ []) ∷ 0 # (20 ∷ 4 ∷ []) ∷ 0 # (22 ∷ 2 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031715 then 4 # (12 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 6 ∷ []) ∷ 0 # (24 ∷ 4 ∷ []) ∷ 1 # (26 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031736 then 0 # (13 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031737 then 2 # (13 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 6 ∷ []) ∷ 1 # (17 ∷ 4 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1031738 then 2 # (13 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ 1 # (19 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 6 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031739 then 4 # (13 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ 1 # (27 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031760 then 0 # (14 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031761 then 2 # (14 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031762 then 2 # (14 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ 1 # (18 ∷ 6 ∷ []) ∷ 0 # (19 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 3 ∷ []) ∷ 0 # (22 ∷ 4 ∷ []) ∷ 0 # (23 ∷ 3 ∷ []) ∷ 1 # (24 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1031833 then
                  if n <ᵇ 1031808 then
                    if n ≡ᵇ 1031763 then 4 # (14 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 1 # (22 ∷ 6 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ 0 # (26 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031784 then 0 # (15 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031785 then 2 # (15 ∷ 6 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031786 then 2 # (15 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 6 ∷ []) ∷ 0 # (23 ∷ 4 ∷ []) ∷ 1 # (25 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1031808 then 0 # (16 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031809 then 2 # (16 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (16 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031810 then 2 # (16 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 8 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 0 # (20 ∷ 8 ∷ []) ∷ 0 # (22 ∷ 6 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031832 then 0 # (17 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1031858 then
                    if n ≡ᵇ 1031833 then 2 # (17 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031834 then 2 # (17 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031856 then 0 # (18 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031857 then 2 # (18 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 8 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1031858 then 2 # (18 ∷ 6 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ 0 # (21 ∷ 9 ∷ []) ∷ 0 # (22 ∷ 8 ∷ []) ∷ 0 # (23 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031880 then 0 # (19 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031881 then 4 # (19 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031904 then 0 # (20 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1031905 then 2 # (20 ∷ 6 ∷ 1 ∷ []) ∷ 1 # (20 ∷ 8 ∷ []) ∷ [] else
                    []
            else
              if n <ᵇ 1032720 then
                if n <ᵇ 1032625 then
                  if n <ᵇ 1032600 then
                    if n ≡ᵇ 1031928 then 0 # (21 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032576 then 0 # (14 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032577 then 2 # (14 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (16 ∷ 7 ∷ []) ∷ 1 # (17 ∷ 6 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032578 then 2 # (14 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (18 ∷ 7 ∷ []) ∷ 0 # (20 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 6 ∷ []) ∷ 1 # (22 ∷ 3 ∷ []) ∷ 0 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 2 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1032600 then 0 # (15 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032601 then 2 # (15 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 7 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032602 then 2 # (15 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 7 ∷ []) ∷ 0 # (21 ∷ 7 ∷ []) ∷ 1 # (23 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032624 then 0 # (16 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1032650 then
                    if n ≡ᵇ 1032625 then 2 # (16 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (17 ∷ 8 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032626 then 2 # (16 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (19 ∷ 8 ∷ []) ∷ 1 # (20 ∷ 7 ∷ []) ∷ 1 # (21 ∷ 6 ∷ []) ∷ 0 # (21 ∷ 8 ∷ []) ∷ 0 # (23 ∷ 6 ∷ []) ∷ 1 # (24 ∷ 3 ∷ []) ∷ 0 # (25 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032648 then 1 # (15 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032649 then 2 # (17 ∷ 7 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1032650 then 2 # (17 ∷ 7 ∷ 3 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 1 # (25 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032672 then 0 # (18 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032673 then 2 # (18 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (18 ∷ 9 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032696 then 0 # (19 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1032697 then 2 # (19 ∷ 7 ∷ 1 ∷ []) ∷ 1 # (19 ∷ 9 ∷ []) ∷ [] else
                    []
              else
                if n <ᵇ 1033512 then
                  if n <ᵇ 1033464 then
                    if n ≡ᵇ 1032720 then 0 # (20 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1033440 then 0 # (16 ∷ 8 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1033441 then 2 # (16 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1033442 then 2 # (16 ∷ 8 ∷ 3 ∷ []) ∷ 1 # (20 ∷ 8 ∷ []) ∷ 1 # (21 ∷ 7 ∷ []) ∷ 1 # (22 ∷ 6 ∷ []) ∷ 1 # (24 ∷ 4 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1033464 then 1 # (16 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1033465 then 2 # (17 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1033488 then 0 # (18 ∷ 8 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1033489 then 2 # (18 ∷ 8 ∷ 1 ∷ []) ∷ [] else
                    []
                else
                  if n <ᵇ 1061208 then
                    if n ≡ᵇ 1033512 then 0 # (19 ∷ 8 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1034304 then 1 # (18 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1061184 then 0 # (16 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 1061185 then 1 # (16 ∷ 8 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                    []
                  else
                    if n ≡ᵇ 1061208 then 1 # (16 ∷ 8 ∷ 3 ∷ []) ∷ [] else
                    if n ≡ᵇ 1061209 then 1 # (16 ∷ 8 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                    if n ≡ᵇ 1061232 then 0 # (18 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 2004504 then 1 # (16 ∷ 8 ∷ 4 ∷ []) ∷ [] else
                    if n ≡ᵇ 34076544 then 0 # (16 ∷ 8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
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

  contract : check P0 32 positive ≡ true
  contract = refl

  cycles : underBound (count P1) Strand.cycle ≡ true
  cycles = refl

module C1 where
  module Strand = Step P0 P1 P2 R1 R2 h0 h1

  contract : check P1 32 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P2) Strand.cycle ≡ true
  cycles = refl
