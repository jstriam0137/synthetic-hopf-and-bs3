{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsResolutionMiddle where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; if_then_else_)
open import Cubical.Data.Nat.Base using (ℕ; _≡ᵇ_; _<ᵇ_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import SteenrodChains
open import AdamsProfiles
open import AdamsResolutionLow public

-- Sparse values of h on the admissible basis, indexed by generator
-- and base-24 word code. Omitted entries are zero. The final tests
-- check d² = 0 on generators and dh + hd = 1 on every positive strand.

private
  table2 : ℕ → Chain
  table2 n =
    if n <ᵇ 7575 then
      if n <ᵇ 649 then
        if n <ᵇ 349 then
          if n <ᵇ 312 then
            if n <ᵇ 75 then
              if n <ᵇ 55 then
                if n ≡ᵇ 12 then 0 # ([]) ∷ [] else
                if n ≡ᵇ 25 then 1 # ([]) ∷ [] else
                if n ≡ᵇ 51 then 4 # ([]) ∷ [] else
                []
              else
                if n ≡ᵇ 55 then 8 # ([]) ∷ 1 # (14 ∷ 1 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 60 then 1 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 63 then 4 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 67 then 8 # (1 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 110 then
                if n ≡ᵇ 75 then 4 # (2 ∷ []) ∷ 3 # (2 ∷ 1 ∷ []) ∷ 2 # (4 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 87 then 4 # (3 ∷ []) ∷ 3 # (3 ∷ 1 ∷ []) ∷ 2 # (5 ∷ []) ∷ 0 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 100 then 5 # ([]) ∷ 4 # (4 ∷ 1 ∷ []) ∷ 4 # (5 ∷ []) ∷ 1 # (10 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 110 then 3 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 112 then 5 # (1 ∷ []) ∷ 4 # (5 ∷ 1 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 124 then 6 # (1 ∷ []) ∷ 5 # (2 ∷ []) ∷ 2 # (9 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ 0 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 160 then 5 # (5 ∷ []) ∷ 4 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 4 # (9 ∷ 1 ∷ []) ∷ 2 # (11 ∷ 1 ∷ []) ∷ 1 # (11 ∷ 5 ∷ []) ∷ 1 # (13 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 331 then
              if n <ᵇ 319 then
                if n ≡ᵇ 312 then 0 # (2 ∷ []) ∷ [] else
                if n ≡ᵇ 314 then 1 # (2 ∷ []) ∷ 0 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 316 then 2 # (2 ∷ []) ∷ 1 # (6 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 319 then 6 # (2 ∷ []) ∷ 2 # (10 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 324 then 0 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 326 then 1 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 328 then 2 # (3 ∷ []) ∷ 1 # (7 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 340 then
                if n ≡ᵇ 331 then 6 # (3 ∷ []) ∷ 5 # (3 ∷ 1 ∷ []) ∷ 2 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 336 then 0 # (4 ∷ []) ∷ [] else
                if n ≡ᵇ 337 then 1 # (2 ∷ 1 ∷ []) ∷ 0 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 338 then 2 # ([]) ∷ 1 # (4 ∷ []) ∷ 0 # (7 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 340 then 2 # (4 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 341 then 4 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 343 then 6 # (4 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (13 ∷ 3 ∷ []) ∷ 0 # (14 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 348 then 0 # (5 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 420 then
            if n <ᵇ 376 then
              if n <ᵇ 360 then
                if n ≡ᵇ 349 then 1 # (3 ∷ 1 ∷ []) ∷ 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 350 then 2 # (1 ∷ []) ∷ 1 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 352 then 3 # (3 ∷ 1 ∷ []) ∷ 2 # (5 ∷ []) ∷ 0 # (9 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 360 then 0 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 364 then 2 # (6 ∷ []) ∷ 0 # (10 ∷ 3 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 372 then 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 375 then 4 # (3 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 388 then
                if n ≡ᵇ 376 then 2 # (7 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 384 then 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 387 then 4 # (4 ∷ 1 ∷ []) ∷ 4 # (5 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 388 then 6 # ([]) ∷ 2 # (8 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 396 then 0 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 400 then 6 # (1 ∷ []) ∷ 2 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 408 then 0 # (10 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 480 then
              if n <ᵇ 444 then
                if n ≡ᵇ 420 then 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 424 then 5 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 432 then 0 # (12 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 444 then 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 445 then 4 # (5 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 456 then 0 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 468 then 0 # (15 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 516 then
                if n ≡ᵇ 480 then 0 # (16 ∷ []) ∷ [] else
                if n ≡ᵇ 492 then 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 493 then 4 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 504 then 0 # (18 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 516 then 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 625 then 2 # ([]) ∷ [] else
                if n ≡ᵇ 637 then 2 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 641 then 4 # (5 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                []
      else
        if n <ᵇ 999 then
          if n <ᵇ 709 then
            if n <ᵇ 677 then
              if n <ᵇ 661 then
                if n ≡ᵇ 649 then 1 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 651 then 4 # (3 ∷ 1 ∷ []) ∷ 4 # (4 ∷ []) ∷ 1 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 653 then 4 # (5 ∷ 1 ∷ []) ∷ 4 # (6 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 661 then 1 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 665 then 4 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 673 then 1 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 675 then 6 # ([]) ∷ 5 # (1 ∷ []) ∷ 4 # (4 ∷ 2 ∷ []) ∷ 2 # (6 ∷ 2 ∷ []) ∷ 3 # (7 ∷ []) ∷ 2 # (8 ∷ []) ∷ 1 # (10 ∷ 2 ∷ []) ∷ 1 # (12 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 688 then
                if n ≡ᵇ 677 then 7 # ([]) ∷ 4 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 685 then 1 # (8 ∷ 1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 687 then 6 # (1 ∷ []) ∷ 4 # (5 ∷ 2 ∷ []) ∷ 3 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ []) ∷ 0 # (11 ∷ 5 ∷ []) ∷ 1 # (13 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 688 then 5 # (2 ∷ 1 ∷ []) ∷ 3 # (7 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 689 then 7 # (1 ∷ []) ∷ 4 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 697 then 1 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 699 then 5 # (2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ 2 ∷ []) ∷ 2 # (7 ∷ 3 ∷ []) ∷ 3 # (8 ∷ 1 ∷ []) ∷ 3 # (9 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 1 # (14 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 937 then
              if n <ᵇ 733 then
                if n ≡ᵇ 709 then 1 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 711 then 4 # (7 ∷ 2 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 721 then 1 # (12 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 733 then 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 745 then 1 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 757 then 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 769 then 1 # (16 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 972 then
                if n ≡ᵇ 937 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 953 then 4 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 963 then 6 # (1 ∷ []) ∷ 4 # (5 ∷ 2 ∷ []) ∷ 3 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ 1 ∷ []) ∷ 2 # (7 ∷ 2 ∷ []) ∷ 2 # (9 ∷ []) ∷ 0 # (11 ∷ 5 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 965 then 7 # (1 ∷ []) ∷ 4 # (8 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 972 then 1 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 973 then 1 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 987 then 4 # (6 ∷ 3 ∷ []) ∷ 3 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 2 # (8 ∷ 3 ∷ []) ∷ 2 # (9 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 988 then 8 # (1 ∷ []) ∷ 7 # (2 ∷ []) ∷ 6 # (4 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 4 # (9 ∷ 1 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 4 # (10 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (13 ∷ 3 ∷ []) ∷ 0 # (14 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 7539 then
            if n <ᵇ 1584 then
              if n <ᵇ 1263 then
                if n ≡ᵇ 999 then 4 # (7 ∷ 3 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 1 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1251 then 7 # ([]) ∷ 1 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 1260 then 1 # (8 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1263 then 7 # (1 ∷ []) ∷ 1 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 1275 then 8 # (1 ∷ []) ∷ 7 # (2 ∷ []) ∷ 6 # (4 ∷ []) ∷ 4 # (7 ∷ 3 ∷ []) ∷ 4 # (9 ∷ 1 ∷ []) ∷ 2 # (9 ∷ 3 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (13 ∷ 3 ∷ []) ∷ 0 # (14 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 1560 then 1 # (10 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1572 then 1 # (11 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1620 then
                if n ≡ᵇ 1584 then 1 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1596 then 3 # (7 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1608 then 1 # (14 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1620 then 1 # (15 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7536 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7537 then 3 # ([]) ∷ [] else
                if n ≡ᵇ 7538 then 3 # (1 ∷ []) ∷ 1 # (4 ∷ 2 ∷ []) ∷ 0 # (7 ∷ 2 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 7560 then
              if n <ᵇ 7549 then
                if n ≡ᵇ 7539 then 3 # (3 ∷ 1 ∷ []) ∷ 3 # (4 ∷ []) ∷ 1 # (8 ∷ 1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 7540 then 2 # (4 ∷ 2 ∷ []) ∷ 0 # (9 ∷ 4 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7548 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7549 then 3 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 7550 then 1 # (5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7551 then 3 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 7552 then 3 # (5 ∷ 1 ∷ []) ∷ 2 # (5 ∷ 2 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 7564 then
                if n ≡ᵇ 7560 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7561 then 3 # (2 ∷ []) ∷ [] else
                if n ≡ᵇ 7562 then 1 # (6 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 1 ∷ []) ∷ 0 # (8 ∷ 3 ∷ []) ∷ 0 # (9 ∷ 2 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 7563 then 3 # (6 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7564 then 2 # (6 ∷ 2 ∷ []) ∷ 0 # (10 ∷ 5 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7572 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7573 then 3 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 7574 then 3 # (3 ∷ 1 ∷ []) ∷ 1 # (7 ∷ 2 ∷ []) ∷ 0 # (9 ∷ 3 ∷ []) ∷ [] else
                []
    else
      if n <ᵇ 7968 then
        if n <ᵇ 7851 then
          if n <ᵇ 7611 then
            if n <ᵇ 7596 then
              if n <ᵇ 7584 then
                if n ≡ᵇ 7575 then 4 # (5 ∷ 1 ∷ []) ∷ 3 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 7576 then 3 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (7 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 5 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7577 then 5 # (3 ∷ []) ∷ 3 # (7 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7584 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7586 then 1 # (8 ∷ 2 ∷ []) ∷ 0 # (9 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 7587 then 4 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 7588 then 2 # (8 ∷ 2 ∷ []) ∷ 2 # (10 ∷ []) ∷ 0 # (12 ∷ 5 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 7599 then
                if n ≡ᵇ 7596 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7597 then 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 3 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 7598 then 3 # (4 ∷ 2 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7599 then 5 # (3 ∷ []) ∷ 4 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (7 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 7600 then 5 # (3 ∷ 1 ∷ []) ∷ 2 # (9 ∷ 2 ∷ []) ∷ 2 # (11 ∷ []) ∷ 0 # (13 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 7608 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7610 then 1 # (10 ∷ 2 ∷ []) ∷ 0 # (10 ∷ 5 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 7646 then
              if n <ᵇ 7623 then
                if n ≡ᵇ 7611 then 4 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 1 ∷ []) ∷ 4 # (9 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7612 then 2 # (10 ∷ 2 ∷ []) ∷ 2 # (11 ∷ 1 ∷ []) ∷ 0 # (14 ∷ 5 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 2 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 7620 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7623 then 4 # (7 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7632 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7634 then 1 # (12 ∷ 2 ∷ []) ∷ 0 # (12 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 7644 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 7680 then
                if n ≡ᵇ 7646 then 3 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (12 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7656 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7658 then 1 # (14 ∷ 2 ∷ []) ∷ 0 # (14 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 7668 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7680 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7692 then 0 # (17 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7848 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7850 then 1 # (6 ∷ 3 ∷ []) ∷ 0 # (12 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 7886 then
            if n <ᵇ 7872 then
              if n <ᵇ 7861 then
                if n ≡ᵇ 7851 then 3 # (6 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7852 then 2 # (6 ∷ 3 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 7860 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7861 then 3 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7862 then 1 # (7 ∷ 3 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 7863 then 3 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7864 then 2 # (7 ∷ 3 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 7876 then
                if n ≡ᵇ 7872 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7874 then 1 # (8 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7875 then 5 # (3 ∷ []) ∷ 4 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (7 ∷ 2 ∷ []) ∷ 3 # (8 ∷ 1 ∷ []) ∷ 3 # (9 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7876 then 5 # (3 ∷ 1 ∷ []) ∷ 2 # (8 ∷ 3 ∷ []) ∷ 2 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 7877 then 4 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 3 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ 1 # (14 ∷ 2 ∷ []) ∷ 0 # (14 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7884 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7885 then 3 # (5 ∷ 1 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 7909 then
              if n <ᵇ 7896 then
                if n ≡ᵇ 7886 then 1 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7887 then 3 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7888 then 2 # (9 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7896 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7898 then 1 # (10 ∷ 3 ∷ []) ∷ 1 # (12 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7899 then 3 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (10 ∷ 1 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ 1 # (14 ∷ 2 ∷ []) ∷ 0 # (14 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7908 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 7932 then
                if n ≡ᵇ 7909 then 3 # (5 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 7910 then 3 # (7 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 7920 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7922 then 1 # (12 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 7932 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7934 then 1 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7944 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 7956 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
                []
      else
        if n <ᵇ 8497 then
          if n <ᵇ 8198 then
            if n <ᵇ 8173 then
              if n <ᵇ 8162 then
                if n ≡ᵇ 7968 then 0 # (16 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8160 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8161 then 1 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (10 ∷ 4 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 8162 then 6 # ([]) ∷ 1 # (8 ∷ 4 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 8163 then 5 # (4 ∷ []) ∷ 4 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ 3 ∷ []) ∷ 3 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 1 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ 2 # (9 ∷ 2 ∷ []) ∷ 2 # (10 ∷ 1 ∷ []) ∷ 1 # (10 ∷ 5 ∷ []) ∷ 2 # (11 ∷ []) ∷ 0 # (12 ∷ 6 ∷ []) ∷ 0 # (14 ∷ 4 ∷ []) ∷ 0 # (15 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8164 then 3 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (8 ∷ 4 ∷ []) ∷ 2 # (11 ∷ 1 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (12 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 1 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ 1 # (14 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 4 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 8172 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 8185 then
                if n ≡ᵇ 8173 then 1 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8174 then 6 # (1 ∷ []) ∷ 1 # (9 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 8184 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 8185 then 1 # (10 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (11 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 8186 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (10 ∷ []) ∷ 1 # (10 ∷ 4 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (12 ∷ 5 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8196 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8197 then 1 # (11 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 8244 then
              if n <ᵇ 8210 then
                if n ≡ᵇ 8198 then 5 # (3 ∷ 1 ∷ []) ∷ 2 # (11 ∷ []) ∷ 1 # (11 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 8208 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8209 then 1 # (12 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (12 ∷ 6 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 8210 then 2 # (12 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8220 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8221 then 1 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 8232 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 8484 then
                if n ≡ᵇ 8244 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8472 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 8473 then 1 # (10 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (12 ∷ 5 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 8474 then 2 # (10 ∷ 1 ∷ []) ∷ 1 # (10 ∷ 5 ∷ []) ∷ 1 # (14 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 8484 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 8485 then 1 # (11 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 8486 then 2 # (11 ∷ 1 ∷ []) ∷ 1 # (11 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 8496 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 180962 then
            if n <ᵇ 15085 then
              if n <ᵇ 8784 then
                if n ≡ᵇ 8497 then 1 # (12 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 8508 then 0 # (13 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 8520 then 0 # (14 ∷ 5 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 8784 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 8796 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 15073 then 6 # ([]) ∷ [] else
                if n ≡ᵇ 15075 then 9 # ([]) ∷ 4 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (11 ∷ []) ∷ 1 # (13 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 15385 then
                if n ≡ᵇ 15085 then 6 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 15097 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (10 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 15109 then 5 # (3 ∷ 1 ∷ []) ∷ 2 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 15121 then 2 # (12 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 15385 then 2 # (10 ∷ 1 ∷ []) ∷ 1 # (14 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 15397 then 2 # (11 ∷ 1 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 180960 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 180961 then 4 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ []) ∷ 3 # (8 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 180996 then
              if n <ᵇ 180974 then
                if n ≡ᵇ 180962 then 5 # (3 ∷ []) ∷ 4 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (7 ∷ 2 ∷ []) ∷ 1 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 3 # (9 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (14 ∷ 3 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 180972 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 180973 then 5 # (3 ∷ []) ∷ 4 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (7 ∷ 2 ∷ []) ∷ 3 # (9 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 180974 then 1 # (9 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 180984 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 180985 then 4 # (6 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (8 ∷ 1 ∷ []) ∷ 4 # (9 ∷ []) ∷ 3 # (9 ∷ 1 ∷ []) ∷ 3 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 180986 then 3 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (10 ∷ 4 ∷ 2 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ 1 # (14 ∷ 2 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 2 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 181272 then
                if n ≡ᵇ 180996 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 180997 then 4 # (7 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 181008 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 181020 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 181272 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 181273 then 3 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (12 ∷ []) ∷ 1 # (12 ∷ 4 ∷ []) ∷ 0 # (13 ∷ 6 ∷ []) ∷ 1 # (14 ∷ 2 ∷ []) ∷ 0 # (14 ∷ 5 ∷ []) ∷ 1 # (15 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 181284 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 181296 then 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                []

h2 : Matrix
h2 k = table2 (code k)

private
  table3 : ℕ → Chain
  table3 n =
    if n <ᵇ 7573 then
      if n <ᵇ 456 then
        if n <ᵇ 350 then
          if n <ᵇ 336 then
            if n <ᵇ 318 then
              if n ≡ᵇ 12 then 0 # ([]) ∷ [] else
              if n ≡ᵇ 312 then 0 # (2 ∷ []) ∷ [] else
              if n ≡ᵇ 314 then 1 # (2 ∷ []) ∷ 0 # (9 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 318 then 4 # (2 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 324 then 0 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 326 then 1 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 330 then 4 # (3 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 339 then
              if n ≡ᵇ 336 then 0 # (4 ∷ []) ∷ [] else
              if n ≡ᵇ 337 then 1 # ([]) ∷ [] else
              if n ≡ᵇ 338 then 2 # (2 ∷ []) ∷ 1 # (4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 339 then 2 # (2 ∷ 1 ∷ []) ∷ 0 # (12 ∷ []) ∷ [] else
              if n ≡ᵇ 341 then 7 # ([]) ∷ 5 # (1 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 348 then 0 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 349 then 1 # (1 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 396 then
            if n <ᵇ 372 then
              if n ≡ᵇ 350 then 2 # (3 ∷ []) ∷ 1 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 360 then 0 # (6 ∷ []) ∷ [] else
              if n ≡ᵇ 362 then 2 # (3 ∷ 1 ∷ []) ∷ 1 # (6 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 372 then 0 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 374 then 1 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 384 then 0 # (8 ∷ []) ∷ [] else
              if n ≡ᵇ 386 then 4 # ([]) ∷ 1 # (8 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 420 then
              if n ≡ᵇ 396 then 0 # (9 ∷ []) ∷ [] else
              if n ≡ᵇ 398 then 4 # (1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
              if n ≡ᵇ 408 then 0 # (10 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 420 then 0 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 432 then 0 # (12 ∷ []) ∷ [] else
              if n ≡ᵇ 444 then 0 # (13 ∷ []) ∷ [] else
              if n ≡ᵇ 445 then 2 # (7 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 951 then
          if n <ᵇ 675 then
            if n <ᵇ 492 then
              if n ≡ᵇ 456 then 0 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 468 then 0 # (15 ∷ []) ∷ [] else
              if n ≡ᵇ 480 then 0 # (16 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 492 then 0 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 504 then 0 # (18 ∷ []) ∷ [] else
              if n ≡ᵇ 639 then 2 # (5 ∷ []) ∷ 0 # (11 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 651 then 2 # (6 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 687 then
              if n ≡ᵇ 675 then 5 # ([]) ∷ 3 # (2 ∷ 1 ∷ []) ∷ 3 # (3 ∷ []) ∷ 2 # (8 ∷ []) ∷ 0 # (14 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 676 then 6 # ([]) ∷ 1 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 685 then 2 # (3 ∷ 1 ∷ []) ∷ 2 # (4 ∷ []) ∷ 0 # (10 ∷ 3 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 687 then 5 # (1 ∷ []) ∷ 2 # (9 ∷ []) ∷ 0 # (15 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 709 then 3 # (1 ∷ []) ∷ 2 # (5 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 733 then 3 # (2 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 939 then 2 # (5 ∷ 2 ∷ []) ∷ 2 # (6 ∷ 1 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 7549 then
            if n <ᵇ 7537 then
              if n ≡ᵇ 951 then 2 # (7 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 963 then 5 # (1 ∷ []) ∷ 2 # (8 ∷ 1 ∷ []) ∷ 0 # (15 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 7536 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 7537 then 2 # ([]) ∷ [] else
              if n ≡ᵇ 7538 then 1 # (4 ∷ 2 ∷ []) ∷ 0 # (11 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7539 then 3 # ([]) ∷ 1 # (6 ∷ 1 ∷ []) ∷ 0 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 7548 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 7561 then
              if n ≡ᵇ 7549 then 2 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 7550 then 1 # (5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7560 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 7561 then 2 # (2 ∷ []) ∷ 0 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 7562 then 2 # (5 ∷ 1 ∷ []) ∷ 1 # (6 ∷ 2 ∷ []) ∷ 0 # (12 ∷ 3 ∷ []) ∷ 0 # (13 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7563 then 3 # (2 ∷ []) ∷ 2 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 7572 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
              []
    else
      if n <ᵇ 7932 then
        if n <ᵇ 7848 then
          if n <ᵇ 7608 then
            if n <ᵇ 7584 then
              if n ≡ᵇ 7573 then 2 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 7574 then 2 # (5 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7575 then 3 # (3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 7584 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7586 then 1 # (8 ∷ 2 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (13 ∷ 4 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 7596 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7598 then 1 # (9 ∷ 2 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 7644 then
              if n ≡ᵇ 7608 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7620 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7632 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 7644 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7656 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7668 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7680 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 7873 then
            if n <ᵇ 7861 then
              if n ≡ᵇ 7848 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 7850 then 1 # (6 ∷ 3 ∷ []) ∷ 2 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 7860 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 7861 then 2 # (3 ∷ 1 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
              if n ≡ᵇ 7862 then 1 # (7 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 7863 then 3 # (3 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 7872 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 7885 then
              if n ≡ᵇ 7873 then 1 # (6 ∷ 1 ∷ []) ∷ 0 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 7874 then 1 # (8 ∷ 3 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 7884 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 7885 then 2 # (5 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 7896 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 7908 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 7920 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 8472 then
          if n <ᵇ 8184 then
            if n <ᵇ 8160 then
              if n ≡ᵇ 7932 then 2 # (5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 7944 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 7956 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 8160 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8161 then 4 # ([]) ∷ [] else
              if n ≡ᵇ 8172 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8173 then 4 # (1 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 8197 then
              if n ≡ᵇ 8184 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8185 then 1 # (10 ∷ []) ∷ [] else
              if n ≡ᵇ 8196 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 8197 then 1 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 8208 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8220 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 8232 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 180961 then
            if n <ᵇ 8496 then
              if n ≡ᵇ 8472 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 8473 then 1 # (10 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 8484 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 8496 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 8508 then 0 # (13 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 8784 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 180960 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 180996 then
              if n ≡ᵇ 180961 then 5 # ([]) ∷ 3 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 180972 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 180973 then 5 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 180984 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 180996 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181008 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181272 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 181284 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              []

h3 : Matrix
h3 k = table3 (code k)

module C2 where
  module Strand = Step P1 P2 P3 R2 R3 h1 h2

  contract : check P2 22 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P3) Strand.cycle ≡ true
  cycles = refl

module C3 where
  module Strand = Step P2 P3 P4 R3 R4 h2 h3

  contract : check P3 22 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P4) Strand.cycle ≡ true
  cycles = refl
