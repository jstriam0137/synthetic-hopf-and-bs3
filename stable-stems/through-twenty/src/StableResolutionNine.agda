{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableResolutionNine where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; if_then_else_)
open import Cubical.Data.Nat.Base using (ℕ; _≡ᵇ_; _<ᵇ_)
open import Cubical.Data.List.Base using ([]; _∷_)
open import SteenrodChains
open import StableProfiles
open import StableResolutionSix public

-- Sparse values of h on the admissible basis, indexed by generator
-- and base-34 word code. Omitted entries are zero. The final tests
-- check d² = 0 on generators and dh + hd = 1 on every positive strand.

private
  table6 : ℕ → Chain
  table6 n =
    if n <ᵇ 29880 then
      if n <ᵇ 1805 then
        if n <ᵇ 1008 then
          if n <ᵇ 892 then
            if n <ᵇ 265 then
              if n <ᵇ 123 then
                if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
                if n ≡ᵇ 49 then 1 # ([]) ∷ [] else
                if n ≡ᵇ 53 then 4 # ([]) ∷ 3 # (1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 123 then 4 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 147 then 4 # (2 ∷ []) ∷ 3 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 174 then 5 # ([]) ∷ 2 # (8 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                if n ≡ᵇ 218 then 3 # (2 ∷ 1 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 866 then
                if n ≡ᵇ 265 then 4 # (3 ∷ []) ∷ 3 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 266 then 3 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 312 then 1 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 864 then 0 # (2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 866 then 1 # (2 ∷ []) ∷ 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 868 then 2 # (2 ∷ []) ∷ 1 # (6 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 888 then 0 # (3 ∷ []) ∷ [] else
                if n ≡ᵇ 890 then 1 # (3 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 937 then
              if n <ᵇ 914 then
                if n ≡ᵇ 892 then 2 # (3 ∷ []) ∷ 1 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 912 then 0 # (4 ∷ []) ∷ [] else
                if n ≡ᵇ 913 then 1 # (2 ∷ 1 ∷ []) ∷ 0 # (14 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 914 then 2 # ([]) ∷ 1 # (4 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 916 then 2 # (4 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 917 then 4 # (2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 936 then 0 # (5 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 964 then
                if n ≡ᵇ 937 then 1 # (3 ∷ 1 ∷ []) ∷ 0 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 938 then 2 # (1 ∷ []) ∷ 1 # (5 ∷ []) ∷ [] else
                if n ≡ᵇ 940 then 3 # (3 ∷ 1 ∷ []) ∷ 2 # (5 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 960 then 0 # (6 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 964 then 2 # (6 ∷ []) ∷ 0 # (18 ∷ 3 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                if n ≡ᵇ 984 then 0 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 987 then 4 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 988 then 2 # (7 ∷ []) ∷ 0 # (19 ∷ 3 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 1224 then
            if n <ᵇ 1104 then
              if n <ᵇ 1032 then
                if n ≡ᵇ 1008 then 0 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 1011 then 4 # (4 ∷ 1 ∷ []) ∷ 4 # (5 ∷ []) ∷ 3 # (5 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1014 then 5 # (2 ∷ []) ∷ 2 # (10 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1032 then 0 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 1036 then 5 # (1 ∷ []) ∷ 2 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 1056 then 0 # (10 ∷ []) ∷ [] else
                if n ≡ᵇ 1080 then 0 # (11 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1130 then
                if n ≡ᵇ 1104 then 0 # (12 ∷ []) ∷ [] else
                if n ≡ᵇ 1106 then 3 # (6 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1128 then 0 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 1129 then 4 # (5 ∷ 1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1130 then 3 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1152 then 0 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 1176 then 0 # (15 ∷ []) ∷ [] else
                if n ≡ᵇ 1200 then 0 # (16 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 1416 then
              if n <ᵇ 1320 then
                if n ≡ᵇ 1224 then 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 1248 then 0 # (18 ∷ []) ∷ [] else
                if n ≡ᵇ 1272 then 0 # (19 ∷ []) ∷ [] else
                if n ≡ᵇ 1296 then 0 # (20 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1320 then 0 # (21 ∷ []) ∷ [] else
                if n ≡ᵇ 1344 then 0 # (22 ∷ []) ∷ [] else
                if n ≡ᵇ 1368 then 0 # (23 ∷ []) ∷ [] else
                if n ≡ᵇ 1392 then 0 # (24 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1757 then
                if n ≡ᵇ 1416 then 0 # (25 ∷ []) ∷ [] else
                if n ≡ᵇ 1729 then 2 # ([]) ∷ [] else
                if n ≡ᵇ 1733 then 4 # (3 ∷ 1 ∷ []) ∷ 4 # (4 ∷ []) ∷ 3 # (5 ∷ []) ∷ 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (18 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1753 then 2 # (1 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1757 then 4 # (5 ∷ []) ∷ 3 # (5 ∷ 1 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 1777 then 1 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 1781 then 4 # (5 ∷ 1 ∷ []) ∷ 4 # (6 ∷ []) ∷ 3 # (6 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1801 then 1 # (7 ∷ []) ∷ [] else
                []
      else
        if n <ᵇ 29520 then
          if n <ᵇ 2621 then
            if n <ᵇ 1873 then
              if n <ᵇ 1827 then
                if n ≡ᵇ 1805 then 4 # (7 ∷ []) ∷ 3 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 1825 then 1 # (8 ∷ []) ∷ [] else
                if n ≡ᵇ 1826 then 4 # (3 ∷ []) ∷ 3 # (4 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1827 then 4 # (4 ∷ 2 ∷ []) ∷ 4 # (5 ∷ 1 ∷ []) ∷ 3 # (6 ∷ 1 ∷ []) ∷ 3 # (7 ∷ []) ∷ 1 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (10 ∷ 2 ∷ []) ∷ 1 # (12 ∷ []) ∷ 0 # (18 ∷ 5 ∷ []) ∷ 0 # (19 ∷ 4 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                if n ≡ᵇ 1829 then 5 # (2 ∷ []) ∷ 4 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (7 ∷ 2 ∷ []) ∷ 4 # (8 ∷ []) ∷ 3 # (9 ∷ []) ∷ 2 # (10 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 1 # (14 ∷ []) ∷ [] else
                if n ≡ᵇ 1849 then 1 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 1851 then 4 # (5 ∷ 2 ∷ []) ∷ 3 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (7 ∷ 1 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1945 then
                if n ≡ᵇ 1873 then 1 # (10 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                if n ≡ᵇ 1875 then 4 # (6 ∷ 2 ∷ []) ∷ 3 # (8 ∷ 1 ∷ []) ∷ 3 # (9 ∷ []) ∷ 1 # (10 ∷ 3 ∷ 1 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 1 # (14 ∷ []) ∷ 0 # (20 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 1897 then 1 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 1921 then 3 # (6 ∷ 1 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 1 # (12 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1945 then 3 # (7 ∷ 1 ∷ []) ∷ 1 # (13 ∷ []) ∷ [] else
                if n ≡ᵇ 1969 then 3 # (7 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 1 # (14 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                if n ≡ᵇ 2593 then 1 # (6 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2597 then 4 # (5 ∷ 2 ∷ []) ∷ 3 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (6 ∷ 1 ∷ []) ∷ 3 # (6 ∷ 2 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 1 # (13 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 29472 then
              if n <ᵇ 2856 then
                if n ≡ᵇ 2621 then 4 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2641 then 1 # (8 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2665 then 1 # (9 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 2737 then 3 # (6 ∷ 2 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 1 # (13 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 2856 then 1 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 4512 then 1 # (10 ∷ 1 ∷ []) ∷ 0 # (22 ∷ []) ∷ [] else
                if n ≡ᵇ 4536 then 1 # (11 ∷ 1 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                if n ≡ᵇ 4584 then 3 # (7 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 29496 then
                if n ≡ᵇ 29472 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29473 then 3 # ([]) ∷ [] else
                if n ≡ᵇ 29474 then 3 # (1 ∷ []) ∷ 1 # (4 ∷ 2 ∷ []) ∷ 0 # (15 ∷ 2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
                if n ≡ᵇ 29476 then 2 # (4 ∷ 2 ∷ []) ∷ 1 # (10 ∷ []) ∷ 0 # (17 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 2 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 29496 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29497 then 3 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 29498 then 1 # (5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29500 then 3 # (5 ∷ 1 ∷ []) ∷ 2 # (5 ∷ 2 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 29593 then
            if n <ᵇ 29546 then
              if n <ᵇ 29523 then
                if n ≡ᵇ 29520 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29521 then 3 # (2 ∷ []) ∷ [] else
                if n ≡ᵇ 29522 then 1 # (6 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 1 ∷ []) ∷ 0 # (16 ∷ 3 ∷ []) ∷ 0 # (17 ∷ 2 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 29523 then 3 # (6 ∷ []) ∷ [] else
                if n ≡ᵇ 29524 then 2 # (6 ∷ 2 ∷ []) ∷ 0 # (18 ∷ 5 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29544 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29545 then 3 # (3 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 29570 then
                if n ≡ᵇ 29546 then 3 # (3 ∷ 1 ∷ []) ∷ 1 # (7 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 29547 then 4 # (5 ∷ 1 ∷ []) ∷ 3 # (7 ∷ []) ∷ [] else
                if n ≡ᵇ 29548 then 3 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 2 # (7 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 29568 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 29570 then 1 # (8 ∷ 2 ∷ []) ∷ 0 # (17 ∷ 4 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                if n ≡ᵇ 29571 then 4 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 4 # (7 ∷ []) ∷ 3 # (7 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 29572 then 2 # (8 ∷ 2 ∷ []) ∷ 2 # (10 ∷ []) ∷ 0 # (20 ∷ 5 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                if n ≡ᵇ 29592 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 29688 then
              if n <ᵇ 29618 then
                if n ≡ᵇ 29593 then 1 # (6 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 3 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                if n ≡ᵇ 29594 then 3 # (4 ∷ 2 ∷ []) ∷ 1 # (11 ∷ []) ∷ [] else
                if n ≡ᵇ 29595 then 4 # (5 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 29616 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 29618 then 1 # (10 ∷ 2 ∷ []) ∷ 1 # (11 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 29640 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29664 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29666 then 1 # (12 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 6 ∷ []) ∷ 0 # (20 ∷ 5 ∷ []) ∷ 0 # (23 ∷ 2 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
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
      if n <ᵇ 32232 then
        if n <ᵇ 30696 then
          if n <ᵇ 30410 then
            if n <ᵇ 30361 then
              if n <ᵇ 30336 then
                if n ≡ᵇ 29880 then 0 # (21 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29904 then 0 # (22 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 29928 then 0 # (23 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 30336 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30338 then 1 # (6 ∷ 3 ∷ []) ∷ 0 # (20 ∷ []) ∷ [] else
                if n ≡ᵇ 30340 then 3 # (6 ∷ 2 ∷ []) ∷ 2 # (6 ∷ 3 ∷ []) ∷ 3 # (7 ∷ 1 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                if n ≡ᵇ 30360 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 30386 then
                if n ≡ᵇ 30361 then 3 # (3 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 30362 then 1 # (7 ∷ 3 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
                if n ≡ᵇ 30364 then 2 # (7 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30384 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 30386 then 1 # (8 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30387 then 4 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (8 ∷ 1 ∷ []) ∷ 3 # (9 ∷ []) ∷ [] else
                if n ≡ᵇ 30408 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30409 then 3 # (5 ∷ 1 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 30504 then
              if n <ᵇ 30456 then
                if n ≡ᵇ 30410 then 1 # (9 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30432 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30434 then 1 # (10 ∷ 3 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 30456 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30457 then 3 # (5 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 30458 then 3 # (7 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 30480 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 30600 then
                if n ≡ᵇ 30504 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30528 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30552 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30576 then 0 # (16 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 30600 then 0 # (17 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30624 then 0 # (18 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30648 then 0 # (19 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30672 then 0 # (20 ∷ 3 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 31344 then
            if n <ᵇ 31226 then
              if n <ᵇ 31201 then
                if n ≡ᵇ 30696 then 0 # (21 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 30720 then 0 # (22 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 31200 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 31201 then 1 # (8 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (18 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 3 ∷ []) ∷ 0 # (22 ∷ []) ∷ [] else
                if n ≡ᵇ 31202 then 2 # (8 ∷ []) ∷ 1 # (8 ∷ 4 ∷ []) ∷ 0 # (19 ∷ 4 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 31224 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31225 then 1 # (9 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 4 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 31272 then
                if n ≡ᵇ 31226 then 5 # (1 ∷ []) ∷ 1 # (9 ∷ 4 ∷ []) ∷ 0 # (21 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 31248 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31249 then 1 # (10 ∷ 2 ∷ 1 ∷ []) ∷ 0 # (19 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 31250 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (10 ∷ []) ∷ 1 # (10 ∷ 4 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ 0 # (20 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 31272 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31273 then 1 # (11 ∷ 2 ∷ 1 ∷ []) ∷ [] else
                if n ≡ᵇ 31296 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31320 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 32064 then
              if n <ᵇ 31440 then
                if n ≡ᵇ 31344 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31368 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31392 then 0 # (16 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31416 then 0 # (17 ∷ 4 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 31440 then 0 # (18 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31464 then 0 # (19 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31488 then 0 # (20 ∷ 4 ∷ []) ∷ [] else
                if n ≡ᵇ 31512 then 0 # (21 ∷ 4 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 32136 then
                if n ≡ᵇ 32064 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 32065 then 1 # (10 ∷ 3 ∷ 1 ∷ []) ∷ 0 # (20 ∷ 5 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (25 ∷ []) ∷ [] else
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
          if n <ᵇ 33864 then
            if n <ᵇ 33000 then
              if n <ᵇ 32304 then
                if n ≡ᵇ 32232 then 0 # (17 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 32256 then 0 # (18 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 32280 then 0 # (19 ∷ 5 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 32304 then 0 # (20 ∷ 5 ∷ []) ∷ [] else
                if n ≡ᵇ 32928 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 32952 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 32976 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 33096 then
                if n ≡ᵇ 33000 then 0 # (15 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 33024 then 0 # (16 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 33048 then 0 # (17 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 33072 then 0 # (18 ∷ 6 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 33096 then 0 # (19 ∷ 6 ∷ []) ∷ [] else
                if n ≡ᵇ 33792 then 0 # (14 ∷ 7 ∷ []) ∷ [] else
                if n ≡ᵇ 33816 then 0 # (15 ∷ 7 ∷ []) ∷ [] else
                if n ≡ᵇ 33840 then 0 # (16 ∷ 7 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 1002241 then
              if n <ᵇ 58945 then
                if n ≡ᵇ 33864 then 0 # (17 ∷ 7 ∷ []) ∷ [] else
                if n ≡ᵇ 33888 then 0 # (18 ∷ 7 ∷ []) ∷ [] else
                if n ≡ᵇ 34656 then 0 # (16 ∷ 8 ∷ []) ∷ [] else
                if n ≡ᵇ 34680 then 0 # (17 ∷ 8 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 58945 then 2 # (8 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
                if n ≡ᵇ 58969 then 5 # (1 ∷ []) ∷ [] else
                if n ≡ᵇ 58993 then 3 # (7 ∷ 2 ∷ []) ∷ 2 # (10 ∷ []) ∷ 1 # (11 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1002240 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1002288 then
                if n ≡ᵇ 1002241 then 4 # (4 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (6 ∷ 2 ∷ []) ∷ 4 # (7 ∷ []) ∷ 3 # (8 ∷ []) ∷ 1 # (10 ∷ 3 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
                if n ≡ᵇ 1002242 then 4 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 1 # (8 ∷ 4 ∷ 2 ∷ []) ∷ 3 # (9 ∷ []) ∷ 0 # (19 ∷ 4 ∷ 2 ∷ []) ∷ 0 # (21 ∷ 4 ∷ []) ∷ 0 # (22 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1002264 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1002265 then 4 # (5 ∷ 2 ∷ 1 ∷ []) ∷ 3 # (9 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1002288 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1002312 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1002336 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1002360 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                []
        else
          if n <ᵇ 1003968 then
            if n <ᵇ 1003128 then
              if n <ᵇ 1002456 then
                if n ≡ᵇ 1002384 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1002408 then 0 # (15 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1002432 then 0 # (16 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1002456 then 0 # (17 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1002480 then 0 # (18 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1002504 then 0 # (19 ∷ 4 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1003104 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1003224 then
                if n ≡ᵇ 1003128 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1003152 then 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1003176 then 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1003200 then 0 # (14 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1003224 then 0 # (15 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1003248 then 0 # (16 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1003272 then 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1003296 then 0 # (18 ∷ 5 ∷ 2 ∷ []) ∷ [] else
                []
          else
            if n <ᵇ 1004880 then
              if n <ᵇ 1004064 then
                if n ≡ᵇ 1003968 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1003992 then 0 # (13 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1004016 then 0 # (14 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1004040 then 0 # (15 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1004064 then 0 # (16 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1004088 then 0 # (17 ∷ 6 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1004832 then 0 # (14 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1004856 then 0 # (15 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                []
            else
              if n <ᵇ 1031784 then
                if n ≡ᵇ 1004880 then 0 # (16 ∷ 7 ∷ 2 ∷ []) ∷ [] else
                if n ≡ᵇ 1031712 then 0 # (12 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1031736 then 0 # (13 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1031760 then 0 # (14 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                []
              else
                if n ≡ᵇ 1031784 then 0 # (15 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1031808 then 0 # (16 ∷ 6 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1032576 then 0 # (14 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                if n ≡ᵇ 1032600 then 0 # (15 ∷ 7 ∷ 3 ∷ []) ∷ [] else
                []

h6 : Matrix
h6 k = table6 (code k)

private
  table7 : ℕ → Chain
  table7 n =
    if n <ᵇ 30456 then
      if n <ᵇ 1897 then
        if n <ᵇ 1034 then
          if n <ᵇ 936 then
            if n <ᵇ 890 then
              if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
              if n ≡ᵇ 864 then 0 # (2 ∷ []) ∷ [] else
              if n ≡ᵇ 866 then 1 # (2 ∷ []) ∷ 0 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 888 then 0 # (3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 890 then 1 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 912 then 0 # (4 ∷ []) ∷ [] else
              if n ≡ᵇ 913 then 1 # ([]) ∷ [] else
              if n ≡ᵇ 914 then 2 # (2 ∷ []) ∷ 1 # (4 ∷ []) ∷ [] else
              if n ≡ᵇ 915 then 2 # (2 ∷ 1 ∷ []) ∷ 0 # (20 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 984 then
              if n ≡ᵇ 936 then 0 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 937 then 1 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 938 then 2 # (3 ∷ []) ∷ 1 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 960 then 0 # (6 ∷ []) ∷ [] else
              if n ≡ᵇ 962 then 2 # (3 ∷ 1 ∷ []) ∷ 1 # (6 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 984 then 0 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 986 then 1 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 1008 then 0 # (8 ∷ []) ∷ [] else
              if n ≡ᵇ 1010 then 4 # ([]) ∷ 1 # (8 ∷ []) ∷ 0 # (23 ∷ []) ∷ [] else
              if n ≡ᵇ 1032 then 0 # (9 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 1224 then
            if n <ᵇ 1128 then
              if n ≡ᵇ 1034 then 4 # (1 ∷ []) ∷ 1 # (9 ∷ []) ∷ [] else
              if n ≡ᵇ 1056 then 0 # (10 ∷ []) ∷ [] else
              if n ≡ᵇ 1080 then 0 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 1104 then 0 # (12 ∷ []) ∷ [] else
              if n ≡ᵇ 1105 then 2 # (6 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1128 then 0 # (13 ∷ []) ∷ [] else
              if n ≡ᵇ 1129 then 2 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 1152 then 0 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 1176 then 0 # (15 ∷ []) ∷ [] else
              if n ≡ᵇ 1200 then 0 # (16 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1344 then
              if n ≡ᵇ 1224 then 0 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 1248 then 0 # (18 ∷ []) ∷ [] else
              if n ≡ᵇ 1272 then 0 # (19 ∷ []) ∷ [] else
              if n ≡ᵇ 1296 then 0 # (20 ∷ []) ∷ [] else
              if n ≡ᵇ 1320 then 0 # (21 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1344 then 0 # (22 ∷ []) ∷ [] else
              if n ≡ᵇ 1368 then 0 # (23 ∷ []) ∷ [] else
              if n ≡ᵇ 1392 then 0 # (24 ∷ []) ∷ [] else
              if n ≡ᵇ 1755 then 2 # (5 ∷ []) ∷ 0 # (19 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1849 then 2 # (3 ∷ 1 ∷ []) ∷ 2 # (4 ∷ []) ∷ 0 # (18 ∷ 3 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 29664 then
          if n <ᵇ 29521 then
            if n <ᵇ 29475 then
              if n ≡ᵇ 1897 then 3 # (1 ∷ []) ∷ 2 # (5 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 2595 then 2 # (5 ∷ 2 ∷ []) ∷ 2 # (6 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 29472 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29473 then 2 # ([]) ∷ [] else
              if n ≡ᵇ 29474 then 1 # (4 ∷ 2 ∷ []) ∷ 0 # (19 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 29475 then 3 # ([]) ∷ 1 # (6 ∷ 1 ∷ []) ∷ 0 # (22 ∷ []) ∷ [] else
              if n ≡ᵇ 29496 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29497 then 2 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 29498 then 1 # (5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29520 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 29546 then
              if n ≡ᵇ 29521 then 2 # (2 ∷ []) ∷ 0 # (19 ∷ []) ∷ [] else
              if n ≡ᵇ 29522 then 2 # (5 ∷ 1 ∷ []) ∷ 1 # (6 ∷ 2 ∷ []) ∷ 0 # (20 ∷ 3 ∷ []) ∷ 0 # (21 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29523 then 3 # (2 ∷ []) ∷ 2 # (7 ∷ []) ∷ 0 # (24 ∷ []) ∷ [] else
              if n ≡ᵇ 29544 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29545 then 2 # (3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 29546 then 2 # (5 ∷ 2 ∷ []) ∷ 1 # (7 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29568 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29592 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29616 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29640 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 29904 then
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
              if n ≡ᵇ 29832 then 0 # (19 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29856 then 0 # (20 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29880 then 0 # (21 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 30384 then
              if n ≡ᵇ 29904 then 0 # (22 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 30336 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30338 then 1 # (6 ∷ 3 ∷ []) ∷ 2 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 30360 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30361 then 2 # (3 ∷ 1 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 30384 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30385 then 1 # (6 ∷ 1 ∷ []) ∷ 0 # (22 ∷ []) ∷ [] else
              if n ≡ᵇ 30408 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30409 then 2 # (5 ∷ 1 ∷ []) ∷ [] else
              if n ≡ᵇ 30432 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
              []
    else
      if n <ᵇ 33000 then
        if n <ᵇ 31344 then
          if n <ᵇ 30672 then
            if n <ᵇ 30552 then
              if n ≡ᵇ 30456 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30480 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30504 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30528 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 30552 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30576 then 0 # (16 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30600 then 0 # (17 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30624 then 0 # (18 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30648 then 0 # (19 ∷ 3 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 31225 then
              if n ≡ᵇ 30672 then 0 # (20 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30696 then 2 # (5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 31200 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31201 then 4 # ([]) ∷ [] else
              if n ≡ᵇ 31224 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 31225 then 4 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 31248 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31272 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31296 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31320 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 32136 then
            if n <ᵇ 31464 then
              if n ≡ᵇ 31344 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31368 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31392 then 0 # (16 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31416 then 0 # (17 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31440 then 0 # (18 ∷ 4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 31464 then 0 # (19 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31488 then 0 # (20 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 32064 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32088 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32112 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 32256 then
              if n ≡ᵇ 32136 then 0 # (13 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32160 then 0 # (14 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32184 then 0 # (15 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32208 then 0 # (16 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32232 then 0 # (17 ∷ 5 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 32256 then 0 # (18 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32280 then 0 # (19 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32928 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 32952 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 32976 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 1003104 then
          if n <ᵇ 1002264 then
            if n <ᵇ 33816 then
              if n ≡ᵇ 33000 then 0 # (15 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 33024 then 0 # (16 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 33048 then 0 # (17 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 33072 then 0 # (18 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 33792 then 0 # (14 ∷ 7 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 33816 then 0 # (15 ∷ 7 ∷ []) ∷ [] else
              if n ≡ᵇ 33840 then 0 # (16 ∷ 7 ∷ []) ∷ [] else
              if n ≡ᵇ 33864 then 0 # (17 ∷ 7 ∷ []) ∷ [] else
              if n ≡ᵇ 34656 then 0 # (16 ∷ 8 ∷ []) ∷ [] else
              if n ≡ᵇ 1002240 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1002384 then
              if n ≡ᵇ 1002264 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002288 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002312 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002336 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002360 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1002384 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002408 then 0 # (15 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002432 then 0 # (16 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002456 then 0 # (17 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002480 then 0 # (18 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 1004016 then
            if n <ᵇ 1003224 then
              if n ≡ᵇ 1003104 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003128 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003152 then 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003176 then 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003200 then 0 # (14 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1003224 then 0 # (15 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003248 then 0 # (16 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003272 then 0 # (17 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003968 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003992 then 0 # (13 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1031712 then
              if n ≡ᵇ 1004016 then 0 # (14 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1004040 then 0 # (15 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1004064 then 0 # (16 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1004832 then 0 # (14 ∷ 7 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1004856 then 0 # (15 ∷ 7 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1031712 then 0 # (12 ∷ 6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1031736 then 0 # (13 ∷ 6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1031760 then 0 # (14 ∷ 6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1031784 then 0 # (15 ∷ 6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1032576 then 0 # (14 ∷ 7 ∷ 3 ∷ []) ∷ [] else
              []

h7 : Matrix
h7 k = table7 (code k)

private
  table8 : ℕ → Chain
  table8 n =
    if n <ᵇ 30528 then
      if n <ᵇ 2952 then
        if n <ᵇ 1032 then
          if n <ᵇ 914 then
            if n <ᵇ 888 then
              if n ≡ᵇ 24 then 0 # ([]) ∷ [] else
              if n ≡ᵇ 864 then 0 # (2 ∷ []) ∷ [] else
              if n ≡ᵇ 865 then 1 # ([]) ∷ [] else
              []
            else
              if n ≡ᵇ 888 then 0 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 889 then 1 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 912 then 0 # (4 ∷ []) ∷ [] else
              if n ≡ᵇ 913 then 2 # ([]) ∷ [] else
              []
          else
            if n <ᵇ 984 then
              if n ≡ᵇ 914 then 2 # (2 ∷ []) ∷ 0 # (21 ∷ []) ∷ [] else
              if n ≡ᵇ 936 then 0 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 937 then 2 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 960 then 0 # (6 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 984 then 0 # (7 ∷ []) ∷ [] else
              if n ≡ᵇ 985 then 2 # (3 ∷ []) ∷ [] else
              if n ≡ᵇ 1008 then 0 # (8 ∷ []) ∷ [] else
              if n ≡ᵇ 1009 then 4 # ([]) ∷ [] else
              []
        else
          if n <ᵇ 1224 then
            if n <ᵇ 1128 then
              if n ≡ᵇ 1032 then 0 # (9 ∷ []) ∷ [] else
              if n ≡ᵇ 1056 then 0 # (10 ∷ []) ∷ [] else
              if n ≡ᵇ 1080 then 0 # (11 ∷ []) ∷ [] else
              if n ≡ᵇ 1104 then 0 # (12 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1128 then 0 # (13 ∷ []) ∷ [] else
              if n ≡ᵇ 1152 then 0 # (14 ∷ []) ∷ [] else
              if n ≡ᵇ 1176 then 0 # (15 ∷ []) ∷ [] else
              if n ≡ᵇ 1200 then 0 # (16 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1320 then
              if n ≡ᵇ 1224 then 0 # (17 ∷ []) ∷ [] else
              if n ≡ᵇ 1248 then 0 # (18 ∷ []) ∷ [] else
              if n ≡ᵇ 1272 then 1 # (2 ∷ []) ∷ [] else
              if n ≡ᵇ 1296 then 0 # (20 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1320 then 0 # (21 ∷ []) ∷ [] else
              if n ≡ᵇ 1344 then 0 # (22 ∷ []) ∷ [] else
              if n ≡ᵇ 1368 then 0 # (23 ∷ []) ∷ [] else
              if n ≡ᵇ 1730 then 3 # ([]) ∷ 2 # (3 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 29712 then
          if n <ᵇ 29521 then
            if n <ᵇ 29474 then
              if n ≡ᵇ 2952 then 3 # (1 ∷ []) ∷ [] else
              if n ≡ᵇ 29472 then 0 # (4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29473 then 1 # (4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 29474 then 4 # ([]) ∷ 5 # ([]) ∷ [] else
              if n ≡ᵇ 29496 then 0 # (5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29497 then 1 # (5 ∷ []) ∷ [] else
              if n ≡ᵇ 29520 then 0 # (6 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 29616 then
              if n ≡ᵇ 29521 then 3 # (1 ∷ []) ∷ 1 # (6 ∷ []) ∷ [] else
              if n ≡ᵇ 29544 then 0 # (7 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29568 then 0 # (8 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29592 then 0 # (9 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 29616 then 0 # (10 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29640 then 0 # (11 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29664 then 0 # (12 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29688 then 0 # (13 ∷ 2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 30336 then
            if n <ᵇ 29808 then
              if n ≡ᵇ 29712 then 0 # (14 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29736 then 0 # (15 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29760 then 0 # (16 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29784 then 0 # (17 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 29808 then 0 # (18 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29832 then 0 # (19 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29856 then 0 # (20 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 29880 then 1 # (4 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 30432 then
              if n ≡ᵇ 30336 then 0 # (6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30360 then 0 # (7 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30384 then 0 # (8 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30408 then 0 # (9 ∷ 3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 30432 then 0 # (10 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30456 then 0 # (11 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30480 then 0 # (12 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30504 then 0 # (13 ∷ 3 ∷ []) ∷ [] else
              []
    else
      if n <ᵇ 33000 then
        if n <ᵇ 31392 then
          if n <ᵇ 31200 then
            if n <ᵇ 30600 then
              if n ≡ᵇ 30528 then 0 # (14 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30552 then 0 # (15 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30576 then 0 # (16 ∷ 3 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 30600 then 0 # (17 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30624 then 0 # (18 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30648 then 0 # (19 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 30672 then 0 # (20 ∷ 3 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 31296 then
              if n ≡ᵇ 31200 then 0 # (8 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31224 then 0 # (9 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31248 then 0 # (10 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31272 then 0 # (11 ∷ 4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 31296 then 0 # (12 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31320 then 0 # (13 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31344 then 0 # (14 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31368 then 0 # (15 ∷ 4 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 32160 then
            if n <ᵇ 32064 then
              if n ≡ᵇ 31392 then 0 # (16 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31416 then 0 # (17 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31440 then 0 # (18 ∷ 4 ∷ []) ∷ [] else
              if n ≡ᵇ 31464 then 0 # (19 ∷ 4 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 32064 then 0 # (10 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32088 then 0 # (11 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32112 then 0 # (12 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32136 then 0 # (13 ∷ 5 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 32256 then
              if n ≡ᵇ 32160 then 0 # (14 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32184 then 0 # (15 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32208 then 0 # (16 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32232 then 0 # (17 ∷ 5 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 32256 then 0 # (18 ∷ 5 ∷ []) ∷ [] else
              if n ≡ᵇ 32928 then 0 # (12 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 32952 then 0 # (13 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 32976 then 0 # (14 ∷ 6 ∷ []) ∷ [] else
              []
      else
        if n <ᵇ 1002456 then
          if n <ᵇ 1002264 then
            if n <ᵇ 33792 then
              if n ≡ᵇ 33000 then 0 # (15 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 33024 then 0 # (16 ∷ 6 ∷ []) ∷ [] else
              if n ≡ᵇ 33048 then 0 # (17 ∷ 6 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 33792 then 0 # (14 ∷ 7 ∷ []) ∷ [] else
              if n ≡ᵇ 33816 then 0 # (15 ∷ 7 ∷ []) ∷ [] else
              if n ≡ᵇ 33840 then 0 # (16 ∷ 7 ∷ []) ∷ [] else
              if n ≡ᵇ 1002240 then 0 # (8 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1002360 then
              if n ≡ᵇ 1002264 then 0 # (9 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002288 then 0 # (10 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002312 then 0 # (11 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002336 then 0 # (12 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1002360 then 0 # (13 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002384 then 0 # (14 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002408 then 0 # (15 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1002432 then 0 # (16 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              []
        else
          if n <ᵇ 1003968 then
            if n <ᵇ 1003176 then
              if n ≡ᵇ 1002456 then 0 # (17 ∷ 4 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003104 then 0 # (10 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003128 then 0 # (11 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003152 then 0 # (12 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1003176 then 0 # (13 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003200 then 0 # (14 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003224 then 0 # (15 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003248 then 0 # (16 ∷ 5 ∷ 2 ∷ []) ∷ [] else
              []
          else
            if n <ᵇ 1004832 then
              if n ≡ᵇ 1003968 then 0 # (12 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1003992 then 0 # (13 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1004016 then 0 # (14 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1004040 then 0 # (15 ∷ 6 ∷ 2 ∷ []) ∷ [] else
              []
            else
              if n ≡ᵇ 1004832 then 0 # (14 ∷ 7 ∷ 2 ∷ []) ∷ [] else
              if n ≡ᵇ 1031712 then 0 # (12 ∷ 6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1031736 then 0 # (13 ∷ 6 ∷ 3 ∷ []) ∷ [] else
              if n ≡ᵇ 1031760 then 0 # (14 ∷ 6 ∷ 3 ∷ []) ∷ [] else
              []

h8 : Matrix
h8 k = table8 (code k)

module C6 where
  module Strand = Step P5 P6 P7 R6 R7 h5 h6

  contract : check P6 32 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P7) Strand.cycle ≡ true
  cycles = refl

module C7 where
  module Strand = Step P6 P7 P8 R7 R8 h6 h7

  contract : check P7 32 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P8) Strand.cycle ≡ true
  cycles = refl

module C8 where
  module Strand = Step P7 P8 P9 R8 R9 h7 h8

  contract : check P8 32 Strand.test ≡ true
  contract = refl

  cycles : underBound (count P9) Strand.cycle ≡ true
  cycles = refl
