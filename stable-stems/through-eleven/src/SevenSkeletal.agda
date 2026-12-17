{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenSkeletal where

-- The product 2·2·12·2·2·3·15·2·2 of the low exponents is prime to 7.
open import Cubical.Foundations.Prelude
import Cubical.HITs.Pushout as P
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.FourthStem using (eta-onto)
open import StemSeven.CircleExponents using (four; five; seven)
open import StemSeven.TripleSix using (twelve)
import SevenLowPeriods as H
open import CellPowers using (Period; step; sphere)

module On (e : Enhanced) where
  open Enhanced e
  abstract
    kill : Period 34560 (P.cofib a₁₀)
    kill = step 9 17280 2 a₁₀
      (step 8 8640 2 a₉
        (step 7 576 15 a₈
          (step 6 192 3 a₇
            (step 5 96 2 a₆
              (step 4 48 2 a₅
                (step 3 4 12 a₄
                  (step 2 2 2 a₃ (sphere 2 2 four) five)
                  twelve)
                (seven eta-onto))
              H.eight)
            H.nine)
          H.ten)
        H.eleven)
      H.twelve
