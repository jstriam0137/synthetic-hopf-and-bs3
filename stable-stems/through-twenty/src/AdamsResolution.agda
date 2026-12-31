{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsResolution where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; if_then_else_)
open import Cubical.Data.Nat.Base using (ℕ; _≡ᵇ_; _<ᵇ_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import SteenrodChains
open import AdamsProfiles
open import AdamsResolutionMiddle public

-- Sparse values of h on the admissible basis, indexed by generator
-- and base-24 word code. Omitted entries are zero. The final tests
-- check d² = 0 on generators and dh + hd = 1 on every positive strand.

private
  table4 : ℕ → Chain
  table4 n =
    if n <ᵇ 7560 then
      if n <ᵇ 408 then
        if n <ᵇ 338 then
          if n <ᵇ 316 then
            if n ≡ᵇ 12 then 0 # ([]) ∷ [] else
            if n ≡ᵇ 51 then 6 # ([]) ∷ 5 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 312 then 0 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 313 then 1 # ([]) ∷ [] else
            []
          else
            if n ≡ᵇ 316 then 4 # (2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
            if n ≡ᵇ 324 then 0 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 325 then 1 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 336 then 0 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 337 then 2 # ([]) ∷ [] else
            []
        else
          if n <ᵇ 373 then
            if n ≡ᵇ 338 then 2 # (2 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
            if n ≡ᵇ 348 then 0 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 349 then 2 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 360 then 0 # (6 ∷ []) ∷ [] else
            if n ≡ᵇ 372 then 0 # (7 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 373 then 2 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 384 then 0 # (8 ∷ []) ∷ [] else
            if n ≡ᵇ 385 then 4 # ([]) ∷ [] else
            if n ≡ᵇ 396 then 0 # (9 ∷ []) ∷ [] else
            if n ≡ᵇ 397 then 4 # (1 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 650 then
          if n <ᵇ 456 then
            if n ≡ᵇ 408 then 0 # (10 ∷ []) ∷ [] else
            if n ≡ᵇ 420 then 1 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 432 then 0 # (12 ∷ []) ∷ [] else
            if n ≡ᵇ 444 then 0 # (13 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 456 then 0 # (14 ∷ []) ∷ [] else
            if n ≡ᵇ 468 then 0 # (15 ∷ []) ∷ [] else
            if n ≡ᵇ 480 then 0 # (16 ∷ []) ∷ [] else
            if n ≡ᵇ 492 then 0 # (17 ∷ []) ∷ [] else
            if n ≡ᵇ 626 then 3 # ([]) ∷ 2 # (3 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 7537 then
            if n ≡ᵇ 650 then 4 # (1 ∷ []) ∷ 3 # (2 ∷ []) ∷ 0 # (16 ∷ []) ∷ [] else
            if n ≡ᵇ 662 then 3 # (3 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
            if n ≡ᵇ 938 then 3 # (2 ∷ 1 ∷ []) ∷ [] else
            if n ≡ᵇ 1020 then 3 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 7536 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 7537 then 1 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 7538 then 4 # ([]) ∷ 5 # ([]) ∷ [] else
            if n ≡ᵇ 7548 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7549 then 1 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 7550 then 4 # (1 ∷ []) ∷ 5 # (1 ∷ []) ∷ [] else
            []
    else
      if n <ᵇ 7884 then
        if n <ᵇ 7620 then
          if n <ᵇ 7573 then
            if n ≡ᵇ 7560 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7561 then 3 # (1 ∷ []) ∷ 1 # (6 ∷ []) ∷ [] else
            if n ≡ᵇ 7562 then 5 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 7572 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 7573 then 2 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 7584 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7585 then 1 # (8 ∷ []) ∷ [] else
            if n ≡ᵇ 7596 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7608 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 7848 then
            if n ≡ᵇ 7620 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7632 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7644 then 1 # (4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7656 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7668 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 7848 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7849 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
            if n ≡ᵇ 7860 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7861 then 1 # (7 ∷ 1 ∷ []) ∷ [] else
            if n ≡ᵇ 7872 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 8208 then
          if n <ᵇ 7944 then
            if n ≡ᵇ 7884 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7896 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7908 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7920 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7932 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 7944 then 1 # (6 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 8160 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 8172 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 8184 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 8196 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 180960 then
            if n ≡ᵇ 8208 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 8220 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 8472 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 8484 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 8496 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 180960 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 180972 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 180984 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 180996 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 181272 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            []

h4 : Matrix
h4 k = table4 (code k)

private
  table5 : ℕ → Chain
  table5 n =
    if n <ᵇ 1032 then
      if n <ᵇ 349 then
        if n <ᵇ 314 then
          if n <ᵇ 85 then
            if n ≡ᵇ 12 then 0 # ([]) ∷ [] else
            if n ≡ᵇ 37 then 1 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 50 then 3 # ([]) ∷ [] else
            if n ≡ᵇ 74 then 4 # (1 ∷ []) ∷ 3 # (2 ∷ []) ∷ 2 # (5 ∷ []) ∷ 0 # (16 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 85 then 3 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 132 then 1 # ([]) ∷ [] else
            if n ≡ᵇ 312 then 0 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 313 then 2 # ([]) ∷ [] else
            []
        else
          if n <ᵇ 336 then
            if n ≡ᵇ 314 then 2 # (2 ∷ []) ∷ 1 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 324 then 0 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 325 then 2 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 326 then 2 # (3 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 336 then 0 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 337 then 1 # (2 ∷ 1 ∷ []) ∷ [] else
            if n ≡ᵇ 338 then 4 # ([]) ∷ 3 # (1 ∷ []) ∷ 2 # (4 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
            if n ≡ᵇ 348 then 0 # (5 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 432 then
          if n <ᵇ 384 then
            if n ≡ᵇ 349 then 1 # (3 ∷ 1 ∷ []) ∷ [] else
            if n ≡ᵇ 350 then 4 # (1 ∷ []) ∷ 2 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 360 then 0 # (6 ∷ []) ∷ [] else
            if n ≡ᵇ 372 then 0 # (7 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 384 then 0 # (8 ∷ []) ∷ [] else
            if n ≡ᵇ 396 then 0 # (9 ∷ []) ∷ [] else
            if n ≡ᵇ 408 then 0 # (10 ∷ []) ∷ [] else
            if n ≡ᵇ 420 then 0 # (11 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 480 then
            if n ≡ᵇ 432 then 0 # (12 ∷ []) ∷ [] else
            if n ≡ᵇ 444 then 1 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 456 then 0 # (14 ∷ []) ∷ [] else
            if n ≡ᵇ 468 then 0 # (15 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 480 then 0 # (16 ∷ []) ∷ [] else
            if n ≡ᵇ 626 then 5 # ([]) ∷ [] else
            if n ≡ᵇ 637 then 1 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 732 then 1 # (4 ∷ []) ∷ [] else
            []
    else
      if n <ᵇ 7872 then
        if n <ᵇ 7596 then
          if n <ᵇ 7549 then
            if n ≡ᵇ 1032 then 1 # (6 ∷ []) ∷ [] else
            if n ≡ᵇ 7536 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7537 then 4 # ([]) ∷ 3 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 7548 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 7549 then 4 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 7560 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7572 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7584 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 7644 then
            if n ≡ᵇ 7596 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7608 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7620 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7632 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 7644 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7656 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 7848 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7860 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 8184 then
          if n <ᵇ 7920 then
            if n ≡ᵇ 7872 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7884 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7896 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7908 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 7920 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 7932 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 8160 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 8172 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 8484 then
            if n ≡ᵇ 8184 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 8196 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 8208 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 8472 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 8484 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 180960 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 180972 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 180984 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            []

h5 : Matrix
h5 k = table5 (code k)

private
  table6 : ℕ → Chain
  table6 n =
    if n <ᵇ 7536 then
      if n <ᵇ 349 then
        if n <ᵇ 324 then
          if n ≡ᵇ 12 then 0 # ([]) ∷ [] else
          if n ≡ᵇ 25 then 1 # ([]) ∷ [] else
          if n ≡ᵇ 156 then 1 # (1 ∷ []) ∷ [] else
          if n ≡ᵇ 312 then 0 # (2 ∷ []) ∷ [] else
          if n ≡ᵇ 314 then 1 # (2 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
          []
        else
          if n ≡ᵇ 324 then 0 # (3 ∷ []) ∷ [] else
          if n ≡ᵇ 326 then 1 # (3 ∷ []) ∷ [] else
          if n ≡ᵇ 336 then 0 # (4 ∷ []) ∷ [] else
          if n ≡ᵇ 337 then 1 # (2 ∷ 1 ∷ []) ∷ 0 # (14 ∷ []) ∷ [] else
          if n ≡ᵇ 338 then 2 # ([]) ∷ 1 # (4 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
          if n ≡ᵇ 348 then 0 # (5 ∷ []) ∷ [] else
          []
      else
        if n <ᵇ 420 then
          if n ≡ᵇ 349 then 1 # (3 ∷ 1 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
          if n ≡ᵇ 360 then 0 # (6 ∷ []) ∷ [] else
          if n ≡ᵇ 372 then 0 # (7 ∷ []) ∷ [] else
          if n ≡ᵇ 384 then 0 # (8 ∷ []) ∷ [] else
          if n ≡ᵇ 396 then 0 # (9 ∷ []) ∷ [] else
          if n ≡ᵇ 408 then 0 # (10 ∷ []) ∷ [] else
          []
        else
          if n ≡ᵇ 420 then 0 # (11 ∷ []) ∷ [] else
          if n ≡ᵇ 432 then 0 # (12 ∷ []) ∷ [] else
          if n ≡ᵇ 444 then 0 # (13 ∷ []) ∷ [] else
          if n ≡ᵇ 456 then 0 # (14 ∷ []) ∷ [] else
          if n ≡ᵇ 468 then 0 # (15 ∷ []) ∷ [] else
          if n ≡ᵇ 625 then 2 # ([]) ∷ [] else
          []
    else
      if n <ᵇ 7872 then
        if n <ᵇ 7608 then
          if n ≡ᵇ 7536 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7548 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7560 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7572 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7584 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7596 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
          []
        else
          if n ≡ᵇ 7608 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7620 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7632 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7644 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7848 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 7860 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
          []
      else
        if n <ᵇ 8172 then
          if n ≡ᵇ 7872 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 7884 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 7896 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 7908 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 7920 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 8160 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
          []
        else
          if n ≡ᵇ 8172 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
          if n ≡ᵇ 8184 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
          if n ≡ᵇ 8196 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
          if n ≡ᵇ 8472 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
          if n ≡ᵇ 180960 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 180972 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
          []

h6 : Matrix
h6 k = table6 (code k)

private
  table7 : ℕ → Chain
  table7 n =
    if n <ᵇ 7560 then
      if n <ᵇ 396 then
        if n <ᵇ 348 then
          if n ≡ᵇ 12 then 0 # ([]) ∷ [] else
          if n ≡ᵇ 312 then 0 # (2 ∷ []) ∷ [] else
          if n ≡ᵇ 324 then 0 # (3 ∷ []) ∷ [] else
          if n ≡ᵇ 336 then 0 # (4 ∷ []) ∷ [] else
          []
        else
          if n ≡ᵇ 348 then 0 # (5 ∷ []) ∷ [] else
          if n ≡ᵇ 360 then 0 # (6 ∷ []) ∷ [] else
          if n ≡ᵇ 372 then 0 # (7 ∷ []) ∷ [] else
          if n ≡ᵇ 384 then 0 # (8 ∷ []) ∷ [] else
          []
      else
        if n <ᵇ 444 then
          if n ≡ᵇ 396 then 0 # (9 ∷ []) ∷ [] else
          if n ≡ᵇ 408 then 0 # (10 ∷ []) ∷ [] else
          if n ≡ᵇ 420 then 0 # (11 ∷ []) ∷ [] else
          if n ≡ᵇ 432 then 0 # (12 ∷ []) ∷ [] else
          []
        else
          if n ≡ᵇ 444 then 0 # (13 ∷ []) ∷ [] else
          if n ≡ᵇ 456 then 0 # (14 ∷ []) ∷ [] else
          if n ≡ᵇ 7536 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7548 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
          []
    else
      if n <ᵇ 7860 then
        if n <ᵇ 7608 then
          if n ≡ᵇ 7560 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7572 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7584 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7596 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
          []
        else
          if n ≡ᵇ 7608 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7620 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7632 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
          if n ≡ᵇ 7848 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
          []
      else
        if n <ᵇ 7908 then
          if n ≡ᵇ 7860 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 7872 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 7884 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 7896 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
          []
        else
          if n ≡ᵇ 7908 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
          if n ≡ᵇ 8160 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
          if n ≡ᵇ 8172 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
          if n ≡ᵇ 8184 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
          if n ≡ᵇ 180960 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
          []

h7 : Matrix
h7 k = table7 (code k)

module C4 where
  module Strand = Step P3 P4 P5 R4 R5 h3 h4

  contract : check P4 22 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P5) Strand.cycle ≡ true
  cycles = refl

module C5 where
  module Strand = Step P4 P5 P6 R5 R6 h4 h5

  contract : check P5 22 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P6) Strand.cycle ≡ true
  cycles = refl

module C6 where
  module Strand = Step P5 P6 P7 R6 R7 h5 h6

  contract : check P6 22 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P7) Strand.cycle ≡ true
  cycles = refl

module C7 where
  module Strand = Step P6 P7 P8 R7 R8 h6 h7

  contract : check P7 22 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P8) Strand.cycle ≡ true
  cycles = refl
