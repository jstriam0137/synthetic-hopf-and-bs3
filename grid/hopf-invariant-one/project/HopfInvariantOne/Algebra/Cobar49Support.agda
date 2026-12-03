{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.Cobar49Support where

-- Static certificate data; no property of the Python discovery heuristic is used.
-- Source JSON SHA-256: f9dd5d556538fc331480574a658cbcc090991cfbf7957606a007f0d98033dfa6
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _≡ᵇ_)
open import Cubical.Data.Bool.Base
open import Cubical.Data.Bool.Properties using (and-zeroʳ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import HopfInvariantOne.Algebra.BooleanReflection using (memberNat)

row1 : ℕ → List ℕ
row1 1 = 10 ∷ 12 ∷ 20 ∷ 26 ∷ 28 ∷ 33 ∷ 34 ∷ 35 ∷ 36 ∷ 38 ∷ 40 ∷ 42 ∷ 43 ∷ 44 ∷ 45 ∷ []
row1 4 = 6 ∷ 8 ∷ 11 ∷ 12 ∷ 19 ∷ 20 ∷ 22 ∷ 23 ∷ 24 ∷ 27 ∷ 28 ∷ 30 ∷ 32 ∷ 33 ∷ 35 ∷ 38 ∷ 40 ∷ []
row1 6 = 5 ∷ 7 ∷ 9 ∷ 15 ∷ 17 ∷ 25 ∷ 33 ∷ 35 ∷ 37 ∷ 39 ∷ []
row1 8 = 2 ∷ 3 ∷ 8 ∷ 12 ∷ 16 ∷ 23 ∷ 25 ∷ 31 ∷ 32 ∷ 33 ∷ 34 ∷ 35 ∷ []
row1 9 = 2 ∷ 38 ∷ []
row1 10 = 2 ∷ 3 ∷ 21 ∷ 29 ∷ 33 ∷ []
row1 11 = 1 ∷ []
row1 12 = 1 ∷ 3 ∷ 4 ∷ 15 ∷ 19 ∷ 27 ∷ 29 ∷ 33 ∷ 34 ∷ []
row1 14 = 1 ∷ 13 ∷ 17 ∷ 29 ∷ 33 ∷ []
row1 16 = 4 ∷ 16 ∷ 17 ∷ 24 ∷ 25 ∷ 28 ∷ 29 ∷ []
row1 18 = 3 ∷ 15 ∷ 23 ∷ 27 ∷ []
row1 20 = 1 ∷ 3 ∷ 4 ∷ 7 ∷ 25 ∷ 26 ∷ []
row1 (suc (suc 20)) = 1 ∷ 5 ∷ 25 ∷ []
row1 (suc (suc (suc (suc 20)))) = 2 ∷ 3 ∷ 7 ∷ 8 ∷ 9 ∷ 20 ∷ 22 ∷ []
row1 (suc (suc (suc (suc (suc 20))))) = 2 ∷ 22 ∷ []
row1 (suc (suc (suc (suc (suc (suc 20)))))) = 2 ∷ 5 ∷ 7 ∷ 19 ∷ 21 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc 20))))))) = 1 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))) = 4 ∷ 5 ∷ 18 ∷ 19 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))) = 4 ∷ 17 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))) = 2 ∷ 8 ∷ 9 ∷ 12 ∷ 13 ∷ 14 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))) = 6 ∷ 12 ∷ 13 ∷ 14 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))) = 2 ∷ 5 ∷ 7 ∷ 11 ∷ 13 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))) = 1 ∷ 2 ∷ 6 ∷ 10 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))) = 1 ∷ 3 ∷ 4 ∷ 5 ∷ 7 ∷ 9 ∷ 10 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))) = 4 ∷ 6 ∷ 8 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))) = 2 ∷ 3 ∷ 4 ∷ 8 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))) = 1 ∷ 3 ∷ 4 ∷ 7 ∷ 8 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))))) = 1 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))))) = 2 ∷ 6 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))))))) = 1 ∷ 2 ∷ 3 ∷ []
row1 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))))))) = 1 ∷ []
row1 _ = []

row2 : ℕ → List ℕ
row2 2 = 11 ∷ 19 ∷ 27 ∷ 35 ∷ 43 ∷ []
row2 3 = 6 ∷ 8 ∷ 12 ∷ 20 ∷ 22 ∷ 24 ∷ 28 ∷ 30 ∷ 31 ∷ 32 ∷ 33 ∷ 37 ∷ 38 ∷ 40 ∷ []
row2 4 = 10 ∷ 18 ∷ 22 ∷ 26 ∷ 30 ∷ 34 ∷ 36 ∷ 37 ∷ []
row2 7 = 8 ∷ 12 ∷ 16 ∷ 32 ∷ 34 ∷ 35 ∷ []
row2 8 = 7 ∷ 11 ∷ 15 ∷ 22 ∷ 24 ∷ 27 ∷ 30 ∷ 32 ∷ 33 ∷ 35 ∷ []
row2 11 = 4 ∷ 34 ∷ 35 ∷ []
row2 12 = 1 ∷ 2 ∷ 3 ∷ 14 ∷ 18 ∷ 26 ∷ 28 ∷ 29 ∷ 32 ∷ 33 ∷ 34 ∷ []
row2 13 = 2 ∷ 33 ∷ []
row2 15 = 4 ∷ 16 ∷ 24 ∷ 28 ∷ []
row2 16 = 3 ∷ 15 ∷ 16 ∷ 23 ∷ 24 ∷ 27 ∷ 28 ∷ 29 ∷ []
row2 19 = 4 ∷ 26 ∷ 27 ∷ []
row2 20 = 1 ∷ 2 ∷ 3 ∷ 6 ∷ 24 ∷ 25 ∷ 26 ∷ []
row2 (suc 20) = 2 ∷ 25 ∷ []
row2 (suc (suc (suc 20))) = 8 ∷ 20 ∷ 22 ∷ 23 ∷ []
row2 (suc (suc (suc (suc 20)))) = 6 ∷ 7 ∷ 8 ∷ 19 ∷ 22 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc 20))))))) = 4 ∷ 18 ∷ 19 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))) = 1 ∷ 3 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))) = 2 ∷ 17 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))) = 4 ∷ 8 ∷ 12 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))) = 2 ∷ 3 ∷ 6 ∷ 7 ∷ 8 ∷ 11 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))) = 1 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))) = 6 ∷ 10 ∷ 12 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))) = 1 ∷ 5 ∷ 6 ∷ 9 ∷ 10 ∷ 11 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))) = 1 ∷ 2 ∷ 5 ∷ 9 ∷ 10 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))) = 4 ∷ 8 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))) = 2 ∷ 8 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))) = 3 ∷ 4 ∷ 6 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))))) = 1 ∷ 3 ∷ []
row2 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))))))))) = 1 ∷ []
row2 _ = []

row3 : ℕ → List ℕ
row3 1 = 11 ∷ 19 ∷ 27 ∷ 35 ∷ 43 ∷ []
row3 _ = []

row4 : ℕ → List ℕ
row4 1 = 6 ∷ 8 ∷ 12 ∷ 20 ∷ 22 ∷ 24 ∷ 28 ∷ 30 ∷ 31 ∷ 32 ∷ 33 ∷ 37 ∷ 38 ∷ 40 ∷ []
row4 4 = 4 ∷ 5 ∷ 6 ∷ 8 ∷ 14 ∷ 16 ∷ 21 ∷ 24 ∷ 29 ∷ 32 ∷ 34 ∷ 35 ∷ 36 ∷ 37 ∷ 38 ∷ []
row4 6 = 2 ∷ 7 ∷ 11 ∷ 15 ∷ 24 ∷ 27 ∷ 28 ∷ 29 ∷ 35 ∷ 38 ∷ []
row4 7 = 1 ∷ 2 ∷ 37 ∷ []
row4 8 = 1 ∷ 2 ∷ 20 ∷ 27 ∷ 28 ∷ 31 ∷ 32 ∷ 33 ∷ 36 ∷ []
row4 10 = 2 ∷ 3 ∷ 34 ∷ []
row4 11 = 1 ∷ []
row4 12 = 1 ∷ []
row4 14 = 3 ∷ 15 ∷ 16 ∷ 23 ∷ 24 ∷ 27 ∷ 28 ∷ 29 ∷ []
row4 16 = 2 ∷ 14 ∷ 22 ∷ 26 ∷ []
row4 18 = 2 ∷ 3 ∷ 26 ∷ []
row4 19 = 1 ∷ []
row4 20 = 1 ∷ []
row4 (suc (suc 20)) = 7 ∷ 8 ∷ 19 ∷ 20 ∷ 21 ∷ []
row4 (suc (suc (suc 20))) = 2 ∷ 21 ∷ []
row4 (suc (suc (suc (suc 20)))) = 1 ∷ 4 ∷ 6 ∷ 18 ∷ 19 ∷ []
row4 (suc (suc (suc (suc (suc (suc 20)))))) = 2 ∷ 3 ∷ 4 ∷ 17 ∷ 18 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc 20))))))) = 1 ∷ 3 ∷ 17 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))) = 1 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))) = 3 ∷ 7 ∷ 8 ∷ 11 ∷ 12 ∷ 13 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))) = 2 ∷ 3 ∷ 4 ∷ 12 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))) = 1 ∷ 4 ∷ 6 ∷ 10 ∷ 11 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))) = 2 ∷ 11 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))) = 2 ∷ 10 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))) = 1 ∷ 4 ∷ 8 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))) = 2 ∷ 3 ∷ 4 ∷ 7 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))) = 4 ∷ 6 ∷ 7 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))) = 3 ∷ []
row4 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))))) = 2 ∷ 4 ∷ []
row4 _ = []

row5 : ℕ → List ℕ
row5 1 = 10 ∷ 18 ∷ 22 ∷ 26 ∷ 30 ∷ 34 ∷ 36 ∷ 37 ∷ []
row5 _ = []

row6 : ℕ → List ℕ
row6 2 = 4 ∷ 5 ∷ 6 ∷ 8 ∷ 14 ∷ 16 ∷ 21 ∷ 24 ∷ 29 ∷ 32 ∷ 34 ∷ 35 ∷ 36 ∷ 37 ∷ 38 ∷ []
row6 5 = 1 ∷ []
row6 6 = 1 ∷ []
row6 7 = 1 ∷ []
row6 9 = 1 ∷ []
row6 15 = 1 ∷ []
row6 17 = 1 ∷ []
row6 (suc (suc 20)) = 1 ∷ []
row6 (suc (suc (suc (suc (suc 20))))) = 1 ∷ []
row6 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))) = 1 ∷ []
row6 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))) = 1 ∷ []
row6 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))) = 1 ∷ []
row6 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))) = 1 ∷ []
row6 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))) = 1 ∷ []
row6 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))) = 1 ∷ []
row6 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))) = 1 ∷ []
row6 _ = []

row7 : ℕ → List ℕ
row7 1 = 4 ∷ 5 ∷ 6 ∷ 8 ∷ 14 ∷ 16 ∷ 21 ∷ 24 ∷ 29 ∷ 32 ∷ 34 ∷ 35 ∷ 36 ∷ 37 ∷ 38 ∷ []
row7 _ = []

row8 : ℕ → List ℕ
row8 1 = 8 ∷ 12 ∷ 16 ∷ 32 ∷ 34 ∷ 35 ∷ []
row8 2 = 2 ∷ 7 ∷ 11 ∷ 15 ∷ 24 ∷ 27 ∷ 28 ∷ 29 ∷ 35 ∷ 38 ∷ []
row8 3 = 1 ∷ []
row8 8 = 1 ∷ 12 ∷ 16 ∷ 25 ∷ 27 ∷ 28 ∷ 29 ∷ 31 ∷ 32 ∷ []
row8 12 = 1 ∷ 14 ∷ 22 ∷ 26 ∷ 28 ∷ []
row8 16 = 1 ∷ 4 ∷ 23 ∷ 24 ∷ []
row8 20 = 4 ∷ 6 ∷ 18 ∷ 19 ∷ []
row8 (suc (suc 20)) = 2 ∷ 18 ∷ []
row8 (suc (suc (suc 20))) = 1 ∷ []
row8 (suc (suc (suc (suc 20)))) = 2 ∷ 16 ∷ []
row8 (suc (suc (suc (suc (suc 20))))) = 1 ∷ []
row8 (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))) = 1 ∷ 6 ∷ 10 ∷ 12 ∷ []
row8 (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))) = 1 ∷ 4 ∷ 10 ∷ 11 ∷ []
row8 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))) = 1 ∷ []
row8 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))) = 2 ∷ 4 ∷ 8 ∷ 9 ∷ []
row8 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))) = 1 ∷ 3 ∷ 4 ∷ 7 ∷ 8 ∷ []
row8 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))) = 4 ∷ 6 ∷ 7 ∷ []
row8 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))) = 1 ∷ []
row8 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))) = 1 ∷ []
row8 _ = []

row9 : ℕ → List ℕ
row9 1 = 7 ∷ 11 ∷ 15 ∷ 22 ∷ 24 ∷ 27 ∷ 30 ∷ 32 ∷ 33 ∷ 35 ∷ []
row9 2 = 2 ∷ 37 ∷ []
row9 3 = 1 ∷ []
row9 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))) = 1 ∷ []
row9 _ = []

row10 : ℕ → List ℕ
row10 2 = 2 ∷ 20 ∷ 27 ∷ 28 ∷ 31 ∷ 32 ∷ 33 ∷ 36 ∷ []
row10 3 = 1 ∷ []
row10 (suc 20) = 1 ∷ []
row10 (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))) = 1 ∷ []
row10 (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))) = 1 ∷ []
row10 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))) = 1 ∷ []
row10 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))) = 1 ∷ []
row10 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))) = 1 ∷ []
row10 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))) = 1 ∷ []
row10 _ = []

row11 : ℕ → List ℕ
row11 1 = 2 ∷ 20 ∷ 27 ∷ 28 ∷ 31 ∷ 32 ∷ 33 ∷ 36 ∷ []
row11 _ = []

row12 : ℕ → List ℕ
row12 1 = 1 ∷ 4 ∷ 34 ∷ 35 ∷ []
row12 2 = 2 ∷ 3 ∷ 34 ∷ []
row12 3 = 1 ∷ []
row12 4 = 1 ∷ 12 ∷ 16 ∷ 25 ∷ 27 ∷ 28 ∷ 29 ∷ 31 ∷ 32 ∷ []
row12 14 = 2 ∷ 22 ∷ []
row12 15 = 1 ∷ []
row12 18 = 2 ∷ 18 ∷ []
row12 19 = 1 ∷ []
row12 (suc (suc (suc (suc (suc (suc (suc 20))))))) = 2 ∷ 9 ∷ []
row12 (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))) = 1 ∷ []
row12 (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))) = 2 ∷ 7 ∷ []
row12 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))) = 2 ∷ 6 ∷ []
row12 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))) = 1 ∷ 2 ∷ 5 ∷ []
row12 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))) = 1 ∷ []
row12 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))) = 2 ∷ 3 ∷ []
row12 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))) = 1 ∷ []
row12 _ = []

row13 : ℕ → List ℕ
row13 1 = 1 ∷ 2 ∷ 3 ∷ 14 ∷ 18 ∷ 26 ∷ 28 ∷ 29 ∷ 32 ∷ 33 ∷ 34 ∷ []
row13 _ = []

row14 : ℕ → List ℕ
row14 1 = 1 ∷ 2 ∷ 33 ∷ []
row14 2 = 12 ∷ 16 ∷ 25 ∷ 27 ∷ 28 ∷ 29 ∷ 31 ∷ 32 ∷ []
row14 13 = 1 ∷ []
row14 17 = 1 ∷ []
row14 (suc (suc (suc (suc (suc (suc 20)))))) = 1 ∷ []
row14 (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))) = 1 ∷ []
row14 (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))) = 1 ∷ []
row14 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))) = 1 ∷ []
row14 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))) = 1 ∷ []
row14 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))) = 1 ∷ []
row14 _ = []

row15 : ℕ → List ℕ
row15 1 = 12 ∷ 16 ∷ 25 ∷ 27 ∷ 28 ∷ 29 ∷ 31 ∷ 32 ∷ []
row15 _ = []

row16 : ℕ → List ℕ
row16 1 = 4 ∷ 16 ∷ 24 ∷ 28 ∷ []
row16 2 = 3 ∷ 15 ∷ 16 ∷ 23 ∷ 24 ∷ 27 ∷ 28 ∷ 29 ∷ []
row16 4 = 1 ∷ 14 ∷ 22 ∷ 26 ∷ 28 ∷ []
row16 16 = 1 ∷ 2 ∷ 16 ∷ []
row16 17 = 1 ∷ []
row16 (suc (suc (suc (suc 20)))) = 1 ∷ 2 ∷ 8 ∷ []
row16 (suc (suc (suc (suc (suc 20))))) = 1 ∷ []
row16 (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))) = 1 ∷ 2 ∷ 4 ∷ []
row16 (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))) = 1 ∷ []
row16 (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))) = 1 ∷ []
row16 _ = []

row17 : ℕ → List ℕ
row17 1 = 3 ∷ 15 ∷ 16 ∷ 23 ∷ 24 ∷ 27 ∷ 28 ∷ 29 ∷ []
row17 _ = []

row18 : ℕ → List ℕ
row18 2 = 2 ∷ 14 ∷ 22 ∷ 26 ∷ []
row18 3 = 1 ∷ []
row18 15 = 1 ∷ []
row18 (suc (suc (suc 20))) = 1 ∷ []
row18 (suc (suc (suc (suc (suc (suc (suc 20))))))) = 1 ∷ []
row18 _ = []

row19 : ℕ → List ℕ
row19 1 = 2 ∷ 14 ∷ 22 ∷ 26 ∷ []
row19 _ = []

row20 : ℕ → List ℕ
row20 1 = 1 ∷ 4 ∷ 26 ∷ 27 ∷ []
row20 2 = 2 ∷ 3 ∷ 26 ∷ []
row20 3 = 1 ∷ []
row20 4 = 1 ∷ 4 ∷ 23 ∷ 24 ∷ []
row20 6 = 2 ∷ 22 ∷ []
row20 7 = 1 ∷ []
row20 (suc (suc (suc (suc (suc 20))))) = 2 ∷ 3 ∷ []
row20 (suc (suc (suc (suc (suc (suc (suc 20))))))) = 1 ∷ []
row20 _ = []

row21 : ℕ → List ℕ
row21 1 = 1 ∷ 2 ∷ 3 ∷ 6 ∷ 24 ∷ 25 ∷ 26 ∷ []
row21 _ = []

row22 : ℕ → List ℕ
row22 1 = 1 ∷ 2 ∷ 25 ∷ []
row22 2 = 4 ∷ 23 ∷ 24 ∷ []
row22 5 = 1 ∷ []
row22 (suc (suc (suc (suc 20)))) = 1 ∷ []
row22 (suc (suc (suc (suc (suc 20))))) = 1 ∷ []
row22 _ = []

row23 : ℕ → List ℕ
row23 1 = 4 ∷ 23 ∷ 24 ∷ []
row23 _ = []

row24 : ℕ → List ℕ
row24 1 = 8 ∷ 20 ∷ 22 ∷ 23 ∷ []
row24 2 = 2 ∷ 7 ∷ 8 ∷ 19 ∷ 20 ∷ 21 ∷ 22 ∷ []
row24 3 = 1 ∷ []
row24 4 = 4 ∷ 6 ∷ 18 ∷ 19 ∷ []
row24 6 = 2 ∷ 18 ∷ []
row24 7 = 1 ∷ []
row24 8 = 1 ∷ 2 ∷ 16 ∷ []
row24 9 = 1 ∷ []
row24 20 = 1 ∷ 2 ∷ 4 ∷ []
row24 (suc 20) = 1 ∷ 2 ∷ 3 ∷ []
row24 (suc (suc 20)) = 1 ∷ []
row24 _ = []

row25 : ℕ → List ℕ
row25 1 = 6 ∷ 7 ∷ 8 ∷ 19 ∷ 22 ∷ []
row25 2 = 2 ∷ 21 ∷ []
row25 3 = 1 ∷ []
row25 (suc (suc 20)) = 1 ∷ []
row25 _ = []

row26 : ℕ → List ℕ
row26 2 = 4 ∷ 6 ∷ 18 ∷ 19 ∷ []
row26 5 = 1 ∷ []
row26 7 = 1 ∷ []
row26 19 = 1 ∷ []
row26 20 = 1 ∷ []
row26 _ = []

row27 : ℕ → List ℕ
row27 1 = 4 ∷ 6 ∷ 18 ∷ 19 ∷ []
row27 _ = []

row28 : ℕ → List ℕ
row28 1 = 4 ∷ 18 ∷ 19 ∷ []
row28 2 = 3 ∷ 4 ∷ 17 ∷ []
row28 4 = 1 ∷ []
row28 5 = 1 ∷ []
row28 18 = 1 ∷ []
row28 _ = []

row29 : ℕ → List ℕ
row29 1 = 1 ∷ 3 ∷ []
row29 2 = 3 ∷ 17 ∷ []
row29 4 = 1 ∷ []
row29 18 = 1 ∷ []
row29 _ = []

row30 : ℕ → List ℕ
row30 1 = 2 ∷ 17 ∷ []
row30 _ = []

row32 : ℕ → List ℕ
row32 1 = 4 ∷ 8 ∷ 12 ∷ []
row32 2 = 3 ∷ 7 ∷ 8 ∷ 11 ∷ 12 ∷ 13 ∷ []
row32 4 = 1 ∷ 6 ∷ 10 ∷ 12 ∷ []
row32 8 = 1 ∷ 2 ∷ 8 ∷ []
row32 9 = 1 ∷ []
row32 12 = 1 ∷ 2 ∷ 4 ∷ []
row32 13 = 1 ∷ []
row32 14 = 1 ∷ []
row32 _ = []

row33 : ℕ → List ℕ
row33 1 = 2 ∷ 3 ∷ 6 ∷ 7 ∷ 8 ∷ 11 ∷ []
row33 2 = 2 ∷ 3 ∷ 4 ∷ 12 ∷ []
row33 3 = 1 ∷ []
row33 4 = 1 ∷ 4 ∷ 10 ∷ 11 ∷ []
row33 5 = 1 ∷ []
row33 6 = 2 ∷ 9 ∷ []
row33 7 = 1 ∷ []
row33 12 = 2 ∷ 3 ∷ []
row33 13 = 1 ∷ []
row33 14 = 1 ∷ []
row33 _ = []

row34 : ℕ → List ℕ
row34 1 = 1 ∷ []
row34 2 = 4 ∷ 6 ∷ 10 ∷ 11 ∷ []
row34 5 = 1 ∷ []
row34 7 = 1 ∷ []
row34 11 = 1 ∷ []
row34 12 = 1 ∷ []
row34 _ = []

row35 : ℕ → List ℕ
row35 1 = 4 ∷ 11 ∷ 12 ∷ []
row35 2 = 2 ∷ 11 ∷ []
row35 3 = 1 ∷ []
row35 4 = 4 ∷ 8 ∷ []
row35 6 = 2 ∷ 7 ∷ []
row35 7 = 1 ∷ []
row35 10 = 2 ∷ 3 ∷ []
row35 11 = 1 ∷ []
row35 _ = []

row36 : ℕ → List ℕ
row36 1 = 1 ∷ 2 ∷ 5 ∷ 6 ∷ 9 ∷ 10 ∷ []
row36 2 = 2 ∷ 10 ∷ []
row36 3 = 1 ∷ 4 ∷ 8 ∷ []
row36 4 = 3 ∷ 4 ∷ 7 ∷ 8 ∷ []
row36 5 = 2 ∷ 7 ∷ []
row36 6 = 2 ∷ 6 ∷ []
row36 7 = 1 ∷ []
row36 9 = 2 ∷ 3 ∷ []
row36 11 = 1 ∷ []
row36 _ = []

row37 : ℕ → List ℕ
row37 1 = 2 ∷ 5 ∷ 9 ∷ 10 ∷ []
row37 4 = 4 ∷ 6 ∷ 7 ∷ []
row37 6 = 2 ∷ 5 ∷ []
row37 7 = 1 ∷ []
row37 8 = 2 ∷ 3 ∷ []
row37 _ = []

row38 : ℕ → List ℕ
row38 1 = 4 ∷ 8 ∷ []
row38 2 = 2 ∷ 8 ∷ []
row38 3 = 1 ∷ []
row38 9 = 1 ∷ []
row38 _ = []

row39 : ℕ → List ℕ
row39 2 = 2 ∷ 7 ∷ []
row39 3 = 1 ∷ []
row39 8 = 1 ∷ []
row39 _ = []

row40 : ℕ → List ℕ
row40 1 = 1 ∷ 2 ∷ 3 ∷ 4 ∷ 6 ∷ 7 ∷ []
row40 2 = 2 ∷ 3 ∷ 6 ∷ []
row40 3 = 1 ∷ []
row40 4 = 1 ∷ []
row40 7 = 1 ∷ []
row40 _ = []

row41 : ℕ → List ℕ
row41 1 = 3 ∷ []
row41 2 = 2 ∷ 5 ∷ []
row41 3 = 1 ∷ []
row41 6 = 1 ∷ []
row41 _ = []

row42 : ℕ → List ℕ
row42 1 = 1 ∷ []
row42 2 = 2 ∷ 4 ∷ []
row42 3 = 1 ∷ []
row42 5 = 1 ∷ []
row42 _ = []

row43 : ℕ → List ℕ
row43 1 = 1 ∷ 2 ∷ 4 ∷ []
row43 _ = []

row45 : ℕ → List ℕ
row45 1 = 1 ∷ []
row45 _ = []

supportRow : ℕ → ℕ → List ℕ
supportRow 1 = row1
supportRow 2 = row2
supportRow 3 = row3
supportRow 4 = row4
supportRow 5 = row5
supportRow 6 = row6
supportRow 7 = row7
supportRow 8 = row8
supportRow 9 = row9
supportRow 10 = row10
supportRow 11 = row11
supportRow 12 = row12
supportRow 13 = row13
supportRow 14 = row14
supportRow 15 = row15
supportRow 16 = row16
supportRow 17 = row17
supportRow 18 = row18
supportRow 19 = row19
supportRow 20 = row20
supportRow (suc 20) = row21
supportRow (suc (suc 20)) = row22
supportRow (suc (suc (suc 20))) = row23
supportRow (suc (suc (suc (suc 20)))) = row24
supportRow (suc (suc (suc (suc (suc 20))))) = row25
supportRow (suc (suc (suc (suc (suc (suc 20)))))) = row26
supportRow (suc (suc (suc (suc (suc (suc (suc 20))))))) = row27
supportRow (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))) = row28
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))) = row29
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))) = row30
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))) = row32
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))) = row33
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))) = row34
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))) = row35
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))) = row36
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))) = row37
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))) = row38
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))) = row39
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))))) = row40
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))))) = row41
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20)))))))))))))))))))))) = row42
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))))))) = row43
supportRow (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc 20))))))))))))))))))))))))) = row45
supportRow _ = λ _ → []

rawSupport : ℕ → ℕ → ℕ → ℕ → Bool
rawSupport a b c d = ((a + b + c + d) ≡ᵇ 49) and memberNat c (supportRow a b)

positiveExponent : ℕ → Bool
positiveExponent 0 = false
positiveExponent (suc n) = true

-- The original support consists only of positive quadruples. This
-- explicit guard also makes the treatment of normalization units uniform.
support : ℕ → ℕ → ℕ → ℕ → Bool
support a b c d = positiveExponent d and (positiveExponent c and
  (positiveExponent b and (positiveExponent a and rawSupport a b c d)))

support-positive : (a b c d : ℕ)
  → support (suc a) (suc b) (suc c) (suc d)
    ≡ rawSupport (suc a) (suc b) (suc c) (suc d)
support-positive a b c d = refl

support-zero₁ : (b c d : ℕ) → support 0 b c d ≡ false
support-zero₁ b c d =
  cong (positiveExponent d and_)
    (cong (positiveExponent c and_) (and-zeroʳ (positiveExponent b))
     ∙ and-zeroʳ (positiveExponent c))
  ∙ and-zeroʳ (positiveExponent d)

support-zero₂ : (a c d : ℕ) → support a 0 c d ≡ false
support-zero₂ a c d =
  cong (positiveExponent d and_) (and-zeroʳ (positiveExponent c))
  ∙ and-zeroʳ (positiveExponent d)

support-zero₃ : (a b d : ℕ) → support a b 0 d ≡ false
support-zero₃ a b d = and-zeroʳ (positiveExponent d)

support-zero₄ : (a b c : ℕ) → support a b c 0 ≡ false
support-zero₄ a b c = refl

target-value : support 1 16 16 16 ≡ true
target-value = refl
