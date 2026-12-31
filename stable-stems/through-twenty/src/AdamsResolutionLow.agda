{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsResolutionLow where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; if_then_else_)
open import Cubical.Data.Nat.Base using (ℕ; _≡ᵇ_; _<ᵇ_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import SteenrodChains
open import AdamsProfiles

-- Sparse values of h on the admissible basis, indexed by generator
-- and base-24 word code. Omitted entries are zero. The final tests
-- check d² = 0 on generators and dh + hd = 1 on every positive strand.

private
  table0 : ℕ → Chain
  table0 n =
    if n <ᵇ 1884 then
      if n <ᵇ 672 then
        if n <ᵇ 324 then
          if n <ᵇ 144 then
            if n <ᵇ 72 then
              if n ≡ᵇ 12 then 0 # ([]) ∷ [] else
              if n ≡ᵇ 24 then 1 # ([]) ∷ [] else
              if n ≡ᵇ 36 then 1 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 48 then 2 # ([]) ∷ [] else
              if n ≡ᵇ 60 then 2 # (1 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 72 then 2 # (2 ∷ []) ∷ 0 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 84 then 2 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 96 then 3 # ([]) ∷ [] else
              if n ≡ᵇ 108 then 3 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 120 then 3 # (2 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
              if n ≡ᵇ 132 then 3 # (3 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 216 then
              if n ≡ᵇ 144 then 3 # (4 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 156 then 3 # (5 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 168 then 3 # (6 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
              if n ≡ᵇ 180 then 3 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 192 then 4 # ([]) ∷ [] else
              if n ≡ᵇ 204 then 4 # (1 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 216 then 4 # (2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 228 then 4 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 240 then 4 # (4 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
              if n ≡ᵇ 252 then 4 # (5 ∷ []) ∷ 1 # (19 ∷ []) ∷ [] else
              if n ≡ᵇ 264 then 4 # (6 ∷ []) ∷ 1 # (19 ∷ 1 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
              if n ≡ᵇ 312 then 0 # (2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 456 then
            if n <ᵇ 384 then
              if n ≡ᵇ 324 then 1 # (2 ∷ []) ∷ [] else
              if n ≡ᵇ 336 then 0 # (4 ∷ []) ∷ [] else
              if n ≡ᵇ 348 then 0 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 360 then 0 # (6 ∷ []) ∷ [] else
              if n ≡ᵇ 372 then 0 # (7 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 384 then 0 # (8 ∷ []) ∷ [] else
              if n ≡ᵇ 396 then 0 # (9 ∷ []) ∷ [] else
              if n ≡ᵇ 408 then 0 # (10 ∷ []) ∷ [] else
              if n ≡ᵇ 420 then 0 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 432 then 0 # (12 ∷ []) ∷ [] else
              if n ≡ᵇ 444 then 0 # (13 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 528 then
              if n ≡ᵇ 456 then 0 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 468 then 0 # (15 ∷ []) ∷ [] else
              if n ≡ᵇ 480 then 0 # (16 ∷ []) ∷ [] else
              if n ≡ᵇ 492 then 0 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 504 then 0 # (18 ∷ []) ∷ [] else
              if n ≡ᵇ 516 then 0 # (19 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 528 then 0 # (20 ∷ []) ∷ [] else
              if n ≡ᵇ 540 then 0 # (21 ∷ []) ∷ [] else
              if n ≡ᵇ 624 then 1 # (4 ∷ []) ∷ [] else
              if n ≡ᵇ 636 then 1 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 648 then 1 # (6 ∷ []) ∷ [] else
              if n ≡ᵇ 660 then 2 # (5 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 1056 then
          if n <ᵇ 804 then
            if n <ᵇ 732 then
              if n ≡ᵇ 672 then 1 # (8 ∷ []) ∷ [] else
              if n ≡ᵇ 684 then 1 # (9 ∷ []) ∷ [] else
              if n ≡ᵇ 696 then 1 # (10 ∷ []) ∷ [] else
              if n ≡ᵇ 708 then 1 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 720 then 1 # (12 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 732 then 1 # (13 ∷ []) ∷ [] else
              if n ≡ᵇ 744 then 1 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 756 then 1 # (15 ∷ []) ∷ [] else
              if n ≡ᵇ 768 then 1 # (16 ∷ []) ∷ [] else
              if n ≡ᵇ 780 then 1 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 792 then 1 # (18 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 984 then
              if n ≡ᵇ 804 then 1 # (19 ∷ []) ∷ [] else
              if n ≡ᵇ 816 then 1 # (20 ∷ []) ∷ [] else
              if n ≡ᵇ 936 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 948 then 2 # (6 ∷ []) ∷ [] else
              if n ≡ᵇ 960 then 1 # (8 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 972 then 2 # (7 ∷ 1 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 984 then 1 # (10 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 996 then 1 # (11 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1008 then 1 # (12 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1020 then 2 # (9 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1032 then 3 # (6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1044 then 3 # (7 ∷ 3 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 1344 then
            if n <ᵇ 1272 then
              if n ≡ᵇ 1056 then 1 # (16 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1068 then 3 # (9 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1080 then 1 # (18 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1092 then 1 # (19 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1248 then 2 # (8 ∷ []) ∷ [] else
              if n ≡ᵇ 1260 then 2 # (9 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1272 then 2 # (10 ∷ []) ∷ [] else
              if n ≡ᵇ 1284 then 2 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 1296 then 2 # (12 ∷ []) ∷ [] else
              if n ≡ᵇ 1308 then 2 # (13 ∷ []) ∷ [] else
              if n ≡ᵇ 1320 then 2 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 1332 then 3 # (11 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1596 then
              if n ≡ᵇ 1344 then 2 # (16 ∷ []) ∷ [] else
              if n ≡ᵇ 1356 then 2 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 1368 then 2 # (18 ∷ []) ∷ [] else
              if n ≡ᵇ 1560 then 2 # (10 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1572 then 2 # (11 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1584 then 2 # (12 ∷ 1 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1596 then 2 # (11 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1608 then 2 # (14 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1620 then 2 # (15 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1632 then 2 # (16 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1644 then 3 # (13 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1872 then 2 # (12 ∷ 2 ∷ []) ∷ 0 # (12 ∷ 5 ∷ []) ∷ [] else
              []
    else
      if n <ᵇ 8484 then
        if n <ᵇ 7860 then
          if n <ᵇ 7596 then
            if n <ᵇ 2196 then
              if n ≡ᵇ 1884 then 2 # (12 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1896 then 3 # (12 ∷ []) ∷ 2 # (15 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 1908 then 3 # (13 ∷ []) ∷ [] else
              if n ≡ᵇ 1920 then 2 # (16 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 2184 then 2 # (14 ∷ 3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 2196 then 3 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 7536 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7548 then 1 # (4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7560 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7572 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7584 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 7668 then
              if n ≡ᵇ 7596 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7608 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7620 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7632 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7644 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7656 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 7668 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7680 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7692 then 0 # (17 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7704 then 0 # (18 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7716 then 0 # (19 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7848 then 1 # (6 ∷ 2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 7992 then
            if n <ᵇ 7920 then
              if n ≡ᵇ 7860 then 1 # (7 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7872 then 1 # (8 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7884 then 1 # (9 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7896 then 1 # (10 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7908 then 1 # (11 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 7920 then 1 # (12 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7932 then 1 # (13 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7944 then 1 # (14 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7956 then 1 # (15 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7968 then 1 # (16 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7980 then 1 # (17 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 8220 then
              if n ≡ᵇ 7992 then 1 # (18 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 8160 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8172 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8184 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8196 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8208 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 8220 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8232 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8244 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8256 then 0 # (16 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8268 then 0 # (17 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8472 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 15420 then
          if n <ᵇ 15072 then
            if n <ᵇ 8544 then
              if n ≡ᵇ 8484 then 2 # (11 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 8496 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 8508 then 2 # (11 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8520 then 0 # (14 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 8532 then 0 # (15 ∷ 5 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 8544 then 0 # (16 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 8784 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 8796 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 8808 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 8820 then 0 # (15 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 9096 then 0 # (14 ∷ 7 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 15144 then
              if n ≡ᵇ 15072 then 1 # (8 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 15084 then 1 # (9 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 15096 then 1 # (10 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 15108 then 1 # (11 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 15120 then 1 # (12 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 15132 then 1 # (13 ∷ 4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 15144 then 1 # (14 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 15156 then 1 # (15 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 15168 then 1 # (16 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 15384 then 1 # (10 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 15396 then 1 # (11 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 15408 then 1 # (12 ∷ 5 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 181008 then
            if n <ᵇ 22608 then
              if n ≡ᵇ 15420 then 2 # (11 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 15432 then 1 # (14 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 15444 then 1 # (15 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 15696 then 1 # (12 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 15708 then 2 # (12 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 15720 then 1 # (14 ∷ 6 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 22608 then 1 # (12 ∷ 6 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 22620 then 2 # (12 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 180960 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 180972 then 1 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 180984 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 180996 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 181296 then
              if n ≡ᵇ 181008 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181020 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181032 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181044 then 0 # (15 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181272 then 1 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181284 then 1 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 181296 then 1 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181308 then 1 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181320 then 1 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181584 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181596 then 0 # (13 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 188496 then 1 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              []

h0 : Matrix
h0 k = table0 (code k)

private
  table1 : ℕ → Chain
  table1 n =
    if n <ᵇ 7596 then
      if n <ᵇ 687 then
        if n <ᵇ 387 then
          if n <ᵇ 328 then
            if n <ᵇ 182 then
              if n <ᵇ 85 then
                if n ≡ᵇ 12 then 0 # ([]) ∷ [] else
                if n ≡ᵇ 36 then 1 # ([]) ∷ [] else
                if n ≡ᵇ 37 then 1 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 50 then 3 # ([]) ∷ [] else
                []
              else
                if n ≡ᵇ 85 then 3 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 86 then 3 # (3 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 99 then 6 # ([]) ∷ [] else
                if n ≡ᵇ 111 then 6 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 123 then 7 # (1 ∷ []) ∷ 6 # (2 ∷ []) ∷ 5 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (7 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 2 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ 0 # (16 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 316 then
                if n ≡ᵇ 182 then 6 # (3 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 312 then 0 # (2 ∷ []) ∷ [] else
                if n ≡ᵇ 313 then 2 # ([]) ∷ [] else
                if n ≡ᵇ 314 then 2 # (2 ∷ []) ∷ 1 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 315 then 4 # (2 ∷ []) ∷ 3 # (2 ∷ 1 ∷ []) ∷ 2 # (6 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 316 then 7 # (2 ∷ []) ∷ 5 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 5 # (9 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 324 then 0 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 325 then 2 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 326 then 2 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 327 then 4 # (3 ∷ []) ∷ 3 # (3 ∷ 1 ∷ []) ∷ 2 # (7 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 351 then
              if n <ᵇ 339 then
                if n ≡ᵇ 328 then 7 # (3 ∷ []) ∷ 6 # (3 ∷ 1 ∷ []) ∷ 4 # (11 ∷ []) ∷ 2 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 336 then 0 # (4 ∷ []) ∷ [] else
                if n ≡ᵇ 337 then 1 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 338 then 4 # ([]) ∷ 3 # (1 ∷ []) ∷ 2 # (4 ∷ []) ∷ 0 # (7 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 339 then 4 # (4 ∷ []) ∷ 2 # (7 ∷ 1 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 1 # (9 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 340 then 9 # (1 ∷ []) ∷ 8 # (2 ∷ 1 ∷ []) ∷ 5 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 4 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ 2 # (16 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 1 # (17 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 348 then 1 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 349 then 1 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 350 then 4 # (1 ∷ []) ∷ 2 # (5 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 372 then
                if n ≡ᵇ 351 then 4 # (5 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 352 then 8 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 360 then 0 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 362 then 3 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 363 then 4 # (6 ∷ []) ∷ 1 # (10 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 3 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 372 then 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 373 then 4 # (1 ∷ []) ∷ 3 # (2 ∷ []) ∷ 2 # (5 ∷ []) ∷ 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 375 then 5 # (5 ∷ 1 ∷ []) ∷ 4 # (7 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 384 then 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 386 then 5 # (3 ∷ []) ∷ 3 # (4 ∷ 1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 492 then
            if n <ᵇ 432 then
              if n <ᵇ 399 then
                if n ≡ᵇ 387 then 7 # ([]) ∷ 6 # (1 ∷ []) ∷ 5 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ 2 ∷ []) ∷ 5 # (7 ∷ []) ∷ 2 # (8 ∷ 4 ∷ []) ∷ 3 # (9 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 396 then 0 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 397 then 3 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 398 then 3 # (5 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 399 then 7 # (1 ∷ []) ∷ 5 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 2 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 408 then 0 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 411 then 6 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 420 then 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 423 then 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 456 then
                if n ≡ᵇ 432 then 0 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 435 then 6 # (4 ∷ 1 ∷ []) ∷ 6 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 444 then 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 445 then 5 # (5 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 446 then 3 # (7 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 456 then 0 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 457 then 5 # (6 ∷ 1 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 468 then 0 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 469 then 5 # (7 ∷ 1 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 480 then 0 # (16 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 637 then
              if n <ᵇ 528 then
                if n ≡ᵇ 492 then 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 493 then 5 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 494 then 6 # (5 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 504 then 0 # (18 ∷ []) ∷ [] else
                if n ≡ᵇ 516 then 0 # (19 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 528 then 0 # (20 ∷ []) ∷ [] else
                if n ≡ᵇ 626 then 5 # ([]) ∷ [] else
                if n ≡ᵇ 627 then 5 # (3 ∷ 1 ∷ []) ∷ 5 # (4 ∷ []) ∷ 4 # (5 ∷ []) ∷ 2 # (6 ∷ 3 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 628 then 8 # (4 ∷ []) ∷ 6 # (4 ∷ 2 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (11 ∷ 2 ∷ []) ∷ 5 # (12 ∷ []) ∷ 1 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 0 # (16 ∷ 4 ∷ []) ∷ 2 # (17 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (18 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 636 then 1 # (4 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 662 then
                if n ≡ᵇ 637 then 1 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 638 then 5 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 639 then 5 # (5 ∷ []) ∷ 2 # (7 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 650 then 5 # (2 ∷ []) ∷ 4 # (3 ∷ []) ∷ 2 # (7 ∷ []) ∷ 1 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 651 then 5 # (5 ∷ 1 ∷ []) ∷ 5 # (6 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 662 then 5 # (3 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 663 then 5 # (7 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 674 then 3 # (4 ∷ 2 ∷ []) ∷ 3 # (5 ∷ 1 ∷ []) ∷ 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (7 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ 2 # (8 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 675 then 8 # ([]) ∷ 5 # (7 ∷ 1 ∷ []) ∷ 5 # (8 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ 1 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 686 then 3 # (5 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
                []
      else
        if n <ᵇ 1057 then
          if n <ᵇ 973 then
            if n <ᵇ 937 then
              if n <ᵇ 723 then
                if n ≡ᵇ 687 then 8 # (1 ∷ []) ∷ 6 # (3 ∷ []) ∷ 5 # (9 ∷ []) ∷ 1 # (15 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 698 then 5 # (4 ∷ 2 ∷ []) ∷ 4 # (5 ∷ 2 ∷ []) ∷ 2 # (8 ∷ 3 ∷ []) ∷ 0 # (10 ∷ 4 ∷ []) ∷ 2 # (11 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 699 then 8 # (2 ∷ []) ∷ 7 # (3 ∷ []) ∷ 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ 5 # (10 ∷ []) ∷ 4 # (11 ∷ []) ∷ 2 # (15 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 711 then 8 # (3 ∷ []) ∷ 5 # (11 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 723 then 6 # (4 ∷ 2 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (11 ∷ 2 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 0 # (18 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 734 then 5 # (6 ∷ 3 ∷ []) ∷ 3 # (11 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 746 then 8 # (2 ∷ []) ∷ 7 # (3 ∷ []) ∷ 6 # (4 ∷ []) ∷ 5 # (10 ∷ []) ∷ 4 # (11 ∷ []) ∷ 2 # (15 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 758 then 8 # (3 ∷ []) ∷ 6 # (5 ∷ []) ∷ 5 # (11 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 936 then 1 # (6 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 960 then
                if n ≡ᵇ 937 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 938 then 5 # (2 ∷ 1 ∷ []) ∷ 4 # (4 ∷ []) ∷ 2 # (7 ∷ 1 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 1 # (9 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 948 then 1 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 949 then 1 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 950 then 5 # (3 ∷ 1 ∷ []) ∷ 4 # (5 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 960 then 1 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 961 then 1 # (8 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 962 then 3 # (5 ∷ 2 ∷ []) ∷ 3 # (6 ∷ 1 ∷ []) ∷ 1 # (10 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 963 then 8 # (1 ∷ []) ∷ 6 # (3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 1 # (15 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 972 then 1 # (9 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 1009 then
              if n <ᵇ 987 then
                if n ≡ᵇ 973 then 1 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 984 then 1 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 985 then 1 # (10 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 986 then 3 # (6 ∷ 3 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 987 then 9 # (1 ∷ []) ∷ 5 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 4 ∷ []) ∷ 5 # (10 ∷ 1 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ 2 # (16 ∷ []) ∷ 1 # (16 ∷ 1 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 996 then 1 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 997 then 1 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 999 then 6 # (5 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 5 # (11 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1008 then 1 # (12 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1033 then
                if n ≡ᵇ 1009 then 1 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1020 then 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 1021 then 3 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1022 then 3 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1032 then 1 # (14 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1033 then 1 # (14 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1044 then 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 1045 then 1 # (15 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1046 then 6 # (5 ∷ 1 ∷ []) ∷ 6 # (6 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 5 # (11 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (20 ∷ []) ∷ [] else
                if n ≡ᵇ 1056 then 1 # (16 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 7536 then
            if n <ᵇ 1275 then
              if n <ᵇ 1250 then
                if n ≡ᵇ 1057 then 1 # (16 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1068 then 1 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 1069 then 5 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1080 then 1 # (18 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1250 then 3 # (8 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 1251 then 9 # ([]) ∷ [] else
                if n ≡ᵇ 1262 then 3 # (9 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 1263 then 9 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 1274 then 3 # (10 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1572 then
                if n ≡ᵇ 1275 then 9 # (2 ∷ []) ∷ 8 # (3 ∷ 1 ∷ []) ∷ 6 # (5 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1298 then 3 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 1310 then 3 # (12 ∷ 1 ∷ []) ∷ 3 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 1322 then 3 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 1562 then 3 # (10 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1572 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1596 then 3 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 1597 then 3 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1598 then 3 # (13 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1885 then 3 # (12 ∷ 1 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 7562 then
              if n <ᵇ 7549 then
                if n ≡ᵇ 7536 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7537 then 4 # ([]) ∷ 3 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 7538 then 2 # (4 ∷ 2 ∷ []) ∷ 0 # (7 ∷ 2 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 7539 then 4 # (4 ∷ 2 ∷ []) ∷ 1 # (8 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7548 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7549 then 4 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 7550 then 2 # (5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7551 then 4 # (5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7560 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7561 then 3 # (2 ∷ 1 ∷ []) ∷ 2 # (6 ∷ []) ∷ 1 # (7 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 7575 then
                if n ≡ᵇ 7562 then 2 # (6 ∷ 2 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 1 # (9 ∷ []) ∷ 0 # (9 ∷ 2 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 7563 then 4 # (6 ∷ 2 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7572 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7573 then 2 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 7574 then 2 # (7 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7575 then 4 # (7 ∷ 2 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7584 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7585 then 5 # (3 ∷ []) ∷ 3 # (4 ∷ 1 ∷ []) ∷ 2 # (8 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 7586 then 2 # (8 ∷ 2 ∷ []) ∷ 1 # (8 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 7587 then 5 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 2 ∷ []) ∷ 5 # (9 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                []
    else
      if n <ᵇ 8196 then
        if n <ᵇ 7873 then
          if n <ᵇ 7657 then
            if n <ᵇ 7621 then
              if n <ᵇ 7608 then
                if n ≡ᵇ 7596 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7597 then 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (8 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7598 then 2 # (9 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7599 then 6 # (3 ∷ 1 ∷ []) ∷ 5 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 3 ∷ []) ∷ 3 # (9 ∷ 3 ∷ []) ∷ 4 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 5 ∷ []) ∷ 4 # (11 ∷ []) ∷ 1 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (14 ∷ 1 ∷ []) ∷ 2 # (15 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7608 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7609 then 2 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 7610 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 2 # (10 ∷ 2 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7611 then 5 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 3 ∷ []) ∷ 4 # (10 ∷ 2 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 1 # (16 ∷ 1 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 2 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 7620 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 7634 then
                if n ≡ᵇ 7621 then 2 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 7622 then 2 # (11 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7623 then 5 # (9 ∷ 3 ∷ []) ∷ 4 # (11 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7632 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7633 then 2 # (12 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7634 then 2 # (12 ∷ 2 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7644 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7645 then 3 # (7 ∷ 3 ∷ []) ∷ 2 # (13 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7646 then 2 # (13 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7656 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 7704 then
              if n <ᵇ 7670 then
                if n ≡ᵇ 7657 then 2 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 7658 then 2 # (14 ∷ 2 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7668 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7669 then 2 # (15 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7670 then 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7680 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7681 then 2 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 7692 then 0 # (17 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7693 then 6 # (5 ∷ 1 ∷ []) ∷ 2 # (17 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 7860 then
                if n ≡ᵇ 7704 then 0 # (18 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7848 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7849 then 2 # (6 ∷ 1 ∷ []) ∷ 1 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 7850 then 2 # (6 ∷ 3 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 7851 then 4 # (6 ∷ 3 ∷ []) ∷ 1 # (14 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7860 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7861 then 2 # (7 ∷ 1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 7862 then 2 # (7 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 7863 then 4 # (7 ∷ 3 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 7872 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 7934 then
            if n <ᵇ 7898 then
              if n <ᵇ 7885 then
                if n ≡ᵇ 7873 then 2 # (8 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7874 then 2 # (8 ∷ 3 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 7875 then 6 # (3 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 3 ∷ []) ∷ 4 # (11 ∷ []) ∷ 1 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (15 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 7884 then 1 # (7 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7885 then 2 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7886 then 2 # (9 ∷ 3 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 7887 then 4 # (9 ∷ 3 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 7896 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7897 then 2 # (10 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 7920 then
                if n ≡ᵇ 7898 then 2 # (10 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7899 then 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 5 # (10 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (14 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (16 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7908 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7909 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7910 then 3 # (11 ∷ []) ∷ 2 # (11 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7920 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7921 then 2 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7922 then 2 # (12 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7932 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7933 then 3 # (11 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 8161 then
              if n <ᵇ 7957 then
                if n ≡ᵇ 7934 then 2 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7944 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7945 then 2 # (14 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7946 then 2 # (14 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7956 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7957 then 2 # (15 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7968 then 0 # (16 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7969 then 2 # (16 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7980 then 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8160 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 8174 then
                if n ≡ᵇ 8161 then 1 # (8 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8162 then 7 # ([]) ∷ 3 # (6 ∷ 3 ∷ []) ∷ 2 # (8 ∷ 4 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 8163 then 5 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 4 ∷ []) ∷ 4 # (9 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 1 # (17 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 8172 then 1 # (8 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8173 then 1 # (8 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 8174 then 7 # (1 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 2 # (9 ∷ 4 ∷ []) ∷ 2 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 8175 then 4 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8184 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8185 then 1 # (10 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8186 then 5 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 5 # (9 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 3 # (11 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ 2 # (14 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                []
      else
        if n <ᵇ 15122 then
          if n <ᵇ 8486 then
            if n <ᵇ 8232 then
              if n <ᵇ 8209 then
                if n ≡ᵇ 8196 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8197 then 1 # (11 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8198 then 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ 4 # (11 ∷ []) ∷ 3 # (11 ∷ 1 ∷ []) ∷ 2 # (11 ∷ 4 ∷ []) ∷ 1 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8208 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 8209 then 1 # (12 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8210 then 6 # (4 ∷ 1 ∷ []) ∷ 6 # (5 ∷ []) ∷ 4 # (12 ∷ []) ∷ 3 # (12 ∷ 1 ∷ []) ∷ 2 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 8220 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8221 then 3 # (11 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8222 then 6 # (5 ∷ 1 ∷ []) ∷ 3 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 8472 then
                if n ≡ᵇ 8232 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8233 then 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8244 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8245 then 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8256 then 0 # (16 ∷ 4 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 8472 then 1 # (10 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8473 then 1 # (10 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8474 then 4 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 5 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 8484 then 1 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8485 then 2 # (11 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 8796 then
              if n <ᵇ 8509 then
                if n ≡ᵇ 8486 then 5 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 3 ∷ []) ∷ 2 # (15 ∷ 1 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 8496 then 1 # (12 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8497 then 1 # (12 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8498 then 4 # (12 ∷ 1 ∷ []) ∷ 2 # (12 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 8508 then 1 # (13 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 8509 then 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8520 then 1 # (14 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8521 then 1 # (14 ∷ 3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8532 then 1 # (15 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8784 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 15084 then
                if n ≡ᵇ 8796 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 8797 then 4 # (12 ∷ 1 ∷ []) ∷ 3 # (12 ∷ 2 ∷ []) ∷ 2 # (12 ∷ 5 ∷ []) ∷ 0 # (14 ∷ 6 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8808 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 15074 then 8 # ([]) ∷ 1 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 15075 then 5 # (8 ∷ 4 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 3 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 5 ∷ 2 ∷ []) ∷ 4 # (12 ∷ 1 ∷ []) ∷ 2 # (12 ∷ 5 ∷ []) ∷ 3 # (13 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 4 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (20 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 15084 then 1 # (8 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 15085 then 1 # (9 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 15086 then 8 # (1 ∷ []) ∷ 6 # (3 ∷ []) ∷ 1 # (15 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 15098 then 8 # (2 ∷ []) ∷ 7 # (3 ∷ []) ∷ 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ 4 # (11 ∷ []) ∷ 3 # (11 ∷ 1 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 2 # (15 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 15110 then 8 # (3 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 180984 then
            if n <ᵇ 15420 then
              if n <ᵇ 15396 then
                if n ≡ᵇ 15122 then 6 # (4 ∷ 2 ∷ []) ∷ 5 # (9 ∷ 3 ∷ []) ∷ 4 # (11 ∷ 2 ∷ []) ∷ 5 # (12 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 0 # (18 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 15384 then 1 # (10 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 15385 then 1 # (10 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 15386 then 9 # (1 ∷ []) ∷ 5 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 4 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 1 # (14 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ 2 # (16 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 15396 then 1 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 15397 then 1 # (11 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 15398 then 6 # (5 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 2 # (17 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 15408 then 1 # (12 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 15409 then 1 # (12 ∷ 5 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 180961 then
                if n ≡ᵇ 15420 then 1 # (13 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 15421 then 1 # (13 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 15432 then 1 # (14 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 22608 then 1 # (12 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 180960 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 180961 then 7 # ([]) ∷ 3 # (6 ∷ 3 ∷ []) ∷ 2 # (12 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 1 # (13 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 180962 then 2 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 180972 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 180973 then 7 # (1 ∷ []) ∷ 3 # (7 ∷ 3 ∷ []) ∷ 2 # (13 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 180974 then 2 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 3 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 181032 then
              if n <ᵇ 180998 then
                if n ≡ᵇ 180984 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 180985 then 5 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 5 # (8 ∷ 1 ∷ []) ∷ 5 # (9 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (10 ∷ 4 ∷ []) ∷ 3 # (11 ∷ []) ∷ 1 # (11 ∷ 4 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ 2 # (13 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 2 # (14 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 180986 then 2 # (10 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ 1 # (14 ∷ 3 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 1 # (17 ∷ []) ∷ 0 # (17 ∷ 2 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 180996 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 180997 then 6 # (3 ∷ 1 ∷ []) ∷ 5 # (9 ∷ 1 ∷ []) ∷ 4 # (11 ∷ []) ∷ 3 # (11 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 180998 then 2 # (11 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 181008 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 181009 then 6 # (4 ∷ 1 ∷ []) ∷ 6 # (5 ∷ []) ∷ 4 # (12 ∷ []) ∷ 3 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 181020 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 181021 then 6 # (5 ∷ 1 ∷ []) ∷ 3 # (9 ∷ 4 ∷ 1 ∷ []) ∷ 2 # (13 ∷ 4 ∷ []) ∷ 2 # (15 ∷ 2 ∷ []) ∷ 1 # (15 ∷ 3 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 181285 then
                if n ≡ᵇ 181032 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 181272 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 181273 then 4 # (10 ∷ 1 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 1 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 181274 then 2 # (10 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (14 ∷ 4 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ 1 # (18 ∷ []) ∷ 0 # (20 ∷ []) ∷ [] else
                if n ≡ᵇ 181284 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 181285 then 5 # (7 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (9 ∷ 3 ∷ []) ∷ 2 # (11 ∷ 5 ∷ []) ∷ 1 # (13 ∷ 4 ∷ []) ∷ 2 # (15 ∷ 1 ∷ []) ∷ 1 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 181296 then 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 181297 then 4 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 181308 then 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 181584 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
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

  contract : check P0 22 positive ≡ true
  contract = refl

  cycles : underBound (count P1) Strand.cycle ≡ true
  cycles = refl

module C1 where
  module Strand = Step P0 P1 P2 R1 R2 h0 h1

  contract : check P1 22 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P2) Strand.cycle ≡ true
  cycles = refl
