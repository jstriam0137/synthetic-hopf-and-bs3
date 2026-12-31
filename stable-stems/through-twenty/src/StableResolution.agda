{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableResolution where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; if_then_else_)
open import Cubical.Data.Nat.Base using (ℕ; _≡ᵇ_; _<ᵇ_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import SteenrodChains
open import StableProfiles
open import StableResolutionNine public

-- Sparse values of h on the admissible basis, indexed by generator
-- and base-34 word code. Omitted entries are zero. The final tests
-- check d² = 0 on generators and dh + hd = 1 on every positive strand.

private
  table9 : ℕ → Chain
  table9 n =
    if n <ᵇ 30456 then
      if n <ᵇ 1272 then
        if n <ᵇ 937 then
          if n <ᵇ 866 then
            if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
            if n ≡ᵇ 73 then 1 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 98 then 3 # ([]) ∷ [] else
            if n ≡ᵇ 456 then 1 # ([]) ∷ [] else
            if n ≡ᵇ 864 then 0 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 865 then 2 # ([]) ∷ [] else
            []
          else
            if n <ᵇ 890 then
              if n ≡ᵇ 866 then 2 # (2 ∷ []) ∷ 1 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 888 then 0 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 889 then 2 # (1 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 890 then 2 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 912 then 0 # (4 ∷ []) ∷ [] else
              if n ≡ᵇ 913 then 1 # (2 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 936 then 0 # (5 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 1104 then
            if n <ᵇ 1008 then
              if n ≡ᵇ 937 then 1 # (3 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 960 then 0 # (6 ∷ []) ∷ [] else
              if n ≡ᵇ 984 then 0 # (7 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1008 then 0 # (8 ∷ []) ∷ [] else
              if n ≡ᵇ 1032 then 0 # (9 ∷ []) ∷ [] else
              if n ≡ᵇ 1056 then 0 # (10 ∷ []) ∷ [] else
              if n ≡ᵇ 1080 then 0 # (11 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1176 then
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
        if n <ᵇ 29664 then
          if n <ᵇ 29496 then
            if n ≡ᵇ 1272 then 0 # (19 ∷ []) ∷ [] else
            if n ≡ᵇ 1296 then 0 # (20 ∷ []) ∷ [] else
            if n ≡ᵇ 1320 then 1 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 1344 then 0 # (22 ∷ []) ∷ [] else
            if n ≡ᵇ 2136 then 1 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 29472 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n <ᵇ 29568 then
              if n ≡ᵇ 29496 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29520 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29544 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 29568 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29592 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29616 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29640 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 29832 then
            if n <ᵇ 29736 then
              if n ≡ᵇ 29664 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29688 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29712 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 29736 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29760 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29784 then 0 # (17 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29808 then 0 # (18 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 30360 then
              if n ≡ᵇ 29832 then 0 # (19 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29856 then 0 # (20 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 30336 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 30360 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30384 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30408 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30432 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
              []
    else
      if n <ᵇ 32232 then
        if n <ᵇ 31296 then
          if n <ᵇ 30600 then
            if n ≡ᵇ 30456 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30480 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30504 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30528 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30552 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30576 then 0 # (16 ∷ 3 ∷ []) ∷ [] else
            []
          else
            if n <ᵇ 31200 then
              if n ≡ᵇ 30600 then 0 # (17 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30624 then 0 # (18 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30648 then 0 # (19 ∷ 3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 31200 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31224 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31248 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31272 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 32064 then
            if n <ᵇ 31368 then
              if n ≡ᵇ 31296 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31320 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31344 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 31368 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31392 then 0 # (16 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31416 then 0 # (17 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31440 then 0 # (18 ∷ 4 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 32136 then
              if n ≡ᵇ 32064 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32088 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32112 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 32136 then 0 # (13 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32160 then 0 # (14 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32184 then 0 # (15 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32208 then 0 # (16 ∷ 5 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 1002384 then
          if n <ᵇ 33816 then
            if n <ᵇ 32976 then
              if n ≡ᵇ 32232 then 0 # (17 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32928 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 32952 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 32976 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 33000 then 0 # (15 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 33024 then 0 # (16 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 33792 then 0 # (14 ∷ 7 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1002288 then
              if n ≡ᵇ 33816 then 0 # (15 ∷ 7 ∷ []) ∷ [] else
              if n ≡ᵇ 1002240 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002264 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1002288 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002312 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002336 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002360 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 1003200 then
            if n <ᵇ 1003104 then
              if n ≡ᵇ 1002384 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002408 then 0 # (15 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002432 then 0 # (16 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1003104 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003128 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003152 then 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003176 then 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1003992 then
              if n ≡ᵇ 1003200 then 0 # (14 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003224 then 0 # (15 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003968 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1003992 then 0 # (13 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1004016 then 0 # (14 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1031712 then 0 # (12 ∷ 6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1031736 then 0 # (13 ∷ 6 ∷ 3 ∷ []) ∷ [] else
              []

h9 : Matrix
h9 k = table9 (code k)

private
  table10 : ℕ → Chain
  table10 n =
    if n <ᵇ 30456 then
      if n <ᵇ 1296 then
        if n <ᵇ 1032 then
          if n <ᵇ 888 then
            if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
            if n ≡ᵇ 49 then 1 # ([]) ∷ [] else
            if n ≡ᵇ 504 then 1 # (1 ∷ []) ∷ [] else
            if n ≡ᵇ 864 then 0 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 866 then 1 # (2 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 888 then 0 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 912 then 0 # (4 ∷ []) ∷ [] else
            if n ≡ᵇ 936 then 0 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 960 then 0 # (6 ∷ []) ∷ [] else
            if n ≡ᵇ 984 then 0 # (7 ∷ []) ∷ [] else
            if n ≡ᵇ 1008 then 0 # (8 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 1152 then
            if n ≡ᵇ 1032 then 0 # (9 ∷ []) ∷ [] else
            if n ≡ᵇ 1056 then 0 # (10 ∷ []) ∷ [] else
            if n ≡ᵇ 1080 then 0 # (11 ∷ []) ∷ [] else
            if n ≡ᵇ 1104 then 0 # (12 ∷ []) ∷ [] else
            if n ≡ᵇ 1128 then 0 # (13 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 1152 then 0 # (14 ∷ []) ∷ [] else
            if n ≡ᵇ 1176 then 0 # (15 ∷ []) ∷ [] else
            if n ≡ᵇ 1200 then 0 # (16 ∷ []) ∷ [] else
            if n ≡ᵇ 1224 then 0 # (17 ∷ []) ∷ [] else
            if n ≡ᵇ 1248 then 0 # (18 ∷ []) ∷ [] else
            if n ≡ᵇ 1272 then 0 # (19 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 29688 then
          if n <ᵇ 29544 then
            if n ≡ᵇ 1296 then 0 # (20 ∷ []) ∷ [] else
            if n ≡ᵇ 1320 then 0 # (21 ∷ []) ∷ [] else
            if n ≡ᵇ 29472 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29496 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29520 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 29544 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29568 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29592 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29616 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29640 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29664 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 29832 then
            if n ≡ᵇ 29688 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29712 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29736 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29760 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29784 then 0 # (17 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29808 then 0 # (18 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 29832 then 0 # (19 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 30336 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30360 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30384 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30408 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30432 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
            []
    else
      if n <ᵇ 32184 then
        if n <ᵇ 31272 then
          if n <ᵇ 30576 then
            if n ≡ᵇ 30456 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30480 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30504 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30528 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30552 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 30576 then 0 # (16 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30600 then 0 # (17 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30624 then 0 # (18 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 31200 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 31224 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 31248 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 31416 then
            if n ≡ᵇ 31272 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 31296 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 31320 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 31344 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 31368 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 31392 then 0 # (16 ∷ 4 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 31416 then 0 # (17 ∷ 4 ∷ []) ∷ [] else
            if n ≡ᵇ 32064 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32088 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32112 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32136 then 0 # (13 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32160 then 0 # (14 ∷ 5 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 1002336 then
          if n <ᵇ 33000 then
            if n ≡ᵇ 32184 then 0 # (15 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32208 then 0 # (16 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32928 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
            if n ≡ᵇ 32952 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
            if n ≡ᵇ 32976 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 33000 then 0 # (15 ∷ 6 ∷ []) ∷ [] else
            if n ≡ᵇ 33792 then 0 # (14 ∷ 7 ∷ []) ∷ [] else
            if n ≡ᵇ 1002240 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002264 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002288 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002312 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 1003152 then
            if n ≡ᵇ 1002336 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002360 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002384 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002408 then 0 # (15 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003104 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003128 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 1003152 then 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003176 then 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003200 then 0 # (14 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003968 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003992 then 0 # (13 ∷ 6 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1031712 then 0 # (12 ∷ 6 ∷ 3 ∷ []) ∷ [] else
            []

h10 : Matrix
h10 k = table10 (code k)

private
  table11 : ℕ → Chain
  table11 n =
    if n <ᵇ 30408 then
      if n <ᵇ 1296 then
        if n <ᵇ 1056 then
          if n <ᵇ 936 then
            if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
            if n ≡ᵇ 864 then 0 # (2 ∷ []) ∷ [] else
            if n ≡ᵇ 888 then 0 # (3 ∷ []) ∷ [] else
            if n ≡ᵇ 912 then 0 # (4 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 936 then 0 # (5 ∷ []) ∷ [] else
            if n ≡ᵇ 960 then 0 # (6 ∷ []) ∷ [] else
            if n ≡ᵇ 984 then 0 # (7 ∷ []) ∷ [] else
            if n ≡ᵇ 1008 then 0 # (8 ∷ []) ∷ [] else
            if n ≡ᵇ 1032 then 0 # (9 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 1176 then
            if n ≡ᵇ 1056 then 0 # (10 ∷ []) ∷ [] else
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
            if n ≡ᵇ 1272 then 0 # (19 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 29664 then
          if n <ᵇ 29544 then
            if n ≡ᵇ 1296 then 0 # (20 ∷ []) ∷ [] else
            if n ≡ᵇ 29472 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29496 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29520 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 29544 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29568 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29592 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29616 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29640 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 29784 then
            if n ≡ᵇ 29664 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29688 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29712 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29736 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29760 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 29784 then 0 # (17 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 29808 then 0 # (18 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 30336 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30360 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30384 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
            []
    else
      if n <ᵇ 32088 then
        if n <ᵇ 31200 then
          if n <ᵇ 30504 then
            if n ≡ᵇ 30408 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30432 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30456 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30480 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 30504 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30528 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30552 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30576 then 0 # (16 ∷ 3 ∷ []) ∷ [] else
            if n ≡ᵇ 30600 then 0 # (17 ∷ 3 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 31320 then
            if n ≡ᵇ 31200 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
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
            if n ≡ᵇ 32064 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
            []
      else
        if n <ᵇ 1002288 then
          if n <ᵇ 32928 then
            if n ≡ᵇ 32088 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32112 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32136 then 0 # (13 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32160 then 0 # (14 ∷ 5 ∷ []) ∷ [] else
            if n ≡ᵇ 32184 then 0 # (15 ∷ 5 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 32928 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
            if n ≡ᵇ 32952 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
            if n ≡ᵇ 32976 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
            if n ≡ᵇ 1002240 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002264 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            []
        else
          if n <ᵇ 1003104 then
            if n ≡ᵇ 1002288 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002312 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002336 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002360 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1002384 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
            []
          else
            if n ≡ᵇ 1003104 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003128 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003152 then 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003176 then 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ [] else
            if n ≡ᵇ 1003968 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
            []

h11 : Matrix
h11 k = table11 (code k)

module C9 where
  module Strand = Step P8 P9 P10 R9 R10 h8 h9

  contract : check P9 32 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P10) Strand.cycle ≡ true
  cycles = refl

module C10 where
  module Strand = Step P9 P10 P11 R10 R11 h9 h10

  contract : check P10 32 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P11) Strand.cycle ≡ true
  cycles = refl

module C11 where
  module Strand = Step P10 P11 P12 R11 R12 h10 h11

  contract : check P11 32 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P12) Strand.cycle ≡ true
  cycles = refl
