{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenSpectrumSigns where

-- The signs for reversing the indicated products of total degree 15.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; class; from-base)
open import SpectrumPairings using (module Pair; read)
open import SuspensionComposition using (module Along; raise)
open import ReadSuspensions using (on-class)
open import JoinInterchange using (normalize-many)
open import SectionMarkings using (module At; on-pairs)
import GradedInterchange as Sign

module EtaLeft = Pair 16 30 (S₊∙ 17) (read 1 14 14) (read 14 1 1) (from-base 15 0)
module EtaRight = Pair 29 30 (S₊∙ 17) (read 14 1 1) (read 1 14 27) (from-base 15 0)

private
  module Eta where
    module A = GroupStr (snd (G 15 0))
    module Lower = Sign.Reflect 31 16 3 (snd (fst (Stem.stabilize 15 3))) (At.to-section 15 0)

    abstract
      compare : (f : Stem.Representative 1 0) (g : Stem.Representative 14 0) →
        EtaRight.product (class 14 1 g) (class 1 14 f) ≡ EtaLeft.product (class 1 14 f) (class 14 1 g)
      compare f g = Cut.positive
        (EtaRight.evaluate (class 14 1 g) (class 1 14 f) (raise 29 15 1 g) (raise 3 2 27 f)
          (on-class 29 15 1 (from-base 14 1) g) (on-class 3 2 27 (from-base 1 14) f))
        (EtaLeft.evaluate (class 1 14 f) (class 14 1 g) (raise 3 2 14 f) (raise 29 15 1 g)
          (on-class 3 2 14 (from-base 1 14) f) (on-class 29 15 1 (from-base 14 1) g))
        (Top.positive 161 refl)
        where
        module Cut = Lower.At 30 17 (raise 29 15 1 g) (raise 3 2 28 f) (raise 3 2 14 f) (raise 29 15 2 g)
        module Top = Sign.Square.Raised 3 2 29 15 f g refl refl refl refl
          (fst (Along.ordinary 3 2 30 f)) (fst (Along.ordinary 3 2 16 f)) refl refl
          (normalize-many 3 2 31 f) (normalize-many 3 2 17 f)

abstract
  eta-sign : (x : fst (G 1 14)) (y : fst (G 14 1)) →
    EtaRight.product y x ≡ EtaLeft.product x y
  eta-sign = on-pairs 1 14 14 1
    (λ x y → EtaRight.product y x ≡ EtaLeft.product x y)
    (λ _ _ → Eta.A.is-set _ _) Eta.compare

module SigmaLeft = Pair 22 30 (S₊∙ 17) (read 7 8 8) (read 8 7 13) (from-base 15 0)
module SigmaRight = Pair 23 30 (S₊∙ 17) (read 8 7 7) (read 7 8 15) (from-base 15 0)

private
  module Sigma where
    module A = GroupStr (snd (G 15 0))
    module Lower = Sign.Reflect 31 16 3 (snd (fst (Stem.stabilize 15 3))) (At.to-section 15 0)

    abstract
      compare : (f : Stem.Representative 7 0) (g : Stem.Representative 8 0) →
        SigmaRight.product (class 8 7 g) (class 7 8 f) ≡ SigmaLeft.product (class 7 8 f) (class 8 7 g)
      compare f g = Cut.positive
        (SigmaRight.evaluate (class 8 7 g) (class 7 8 f) (raise 17 9 7 g) (raise 15 8 15 f)
          (on-class 17 9 7 (from-base 8 7) g) (on-class 15 8 15 (from-base 7 8) f))
        (SigmaLeft.evaluate (class 7 8 f) (class 8 7 g) (raise 15 8 8 f) (raise 17 9 13 g)
          (on-class 15 8 8 (from-base 7 8) f) (on-class 17 9 13 (from-base 8 7) g))
        (Top.positive 350 refl)
        where
        module Cut = Lower.At 24 23 (raise 17 9 7 g) (raise 15 8 16 f) (raise 15 8 8 f) (raise 17 9 14 g)
        module Top = Sign.Square.Raised 15 8 17 9 f g refl refl refl refl
          (fst (Along.ordinary 15 8 18 f)) (fst (Along.ordinary 15 8 10 f)) refl refl
          (normalize-many 15 8 19 f) (normalize-many 15 8 11 f)

abstract
  sigma-sign : (x : fst (G 7 8)) (y : fst (G 8 7)) →
    SigmaRight.product y x ≡ SigmaLeft.product x y
  sigma-sign = on-pairs 7 8 8 7
    (λ x y → SigmaRight.product y x ≡ SigmaLeft.product x y)
    (λ _ _ → Sigma.A.is-set _ _) Sigma.compare

module SixLeft = Pair 21 30 (S₊∙ 17) (read 6 9 9) (read 9 6 11) (from-base 15 0)
module SixRight = Pair 24 30 (S₊∙ 17) (read 9 6 6) (read 6 9 17) (from-base 15 0)

private
  module Six where
    module A = GroupStr (snd (G 15 0))
    module Lower = Sign.Reflect 31 16 3 (snd (fst (Stem.stabilize 15 3))) (At.to-section 15 0)

    abstract
      compare : (f : Stem.Representative 6 0) (g : Stem.Representative 9 0) →
        SixRight.product (class 9 6 g) (class 6 9 f) ≡ SixLeft.product (class 6 9 f) (class 9 6 g)
      compare f g = Cut.positive
        (SixRight.evaluate (class 9 6 g) (class 6 9 f) (raise 19 10 6 g) (raise 13 7 17 f)
          (on-class 19 10 6 (from-base 9 6) g) (on-class 13 7 17 (from-base 6 9) f))
        (SixLeft.evaluate (class 6 9 f) (class 9 6 g) (raise 13 7 9 f) (raise 19 10 11 g)
          (on-class 13 7 9 (from-base 6 9) f) (on-class 19 10 11 (from-base 9 6) g))
        (Top.positive 341 refl)
        where
        module Cut = Lower.At 25 22 (raise 19 10 6 g) (raise 13 7 18 f) (raise 13 7 9 f) (raise 19 10 12 g)
        module Top = Sign.Square.Raised 13 7 19 10 f g refl refl refl refl
          (fst (Along.ordinary 13 7 20 f)) (fst (Along.ordinary 13 7 11 f)) refl refl
          (normalize-many 13 7 21 f) (normalize-many 13 7 12 f)

abstract
  six-sign : (x : fst (G 6 9)) (y : fst (G 9 6)) →
    SixRight.product y x ≡ SixLeft.product x y
  six-sign = on-pairs 6 9 9 6
    (λ x y → SixRight.product y x ≡ SixLeft.product x y)
    (λ _ _ → Six.A.is-set _ _) Six.compare
