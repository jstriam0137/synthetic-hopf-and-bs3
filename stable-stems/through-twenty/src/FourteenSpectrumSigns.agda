{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenSpectrumSigns where

-- The signs for reversing the indicated products of total degree 14.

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

module NuLeft = Pair 17 28 (S₊∙ 16) (read 3 11 11) (read 11 3 5) (from-base 14 0)
module NuRight = Pair 25 28 (S₊∙ 16) (read 11 3 3) (read 3 11 21) (from-base 14 0)

private
  module Quaternion where
    module A = GroupStr (snd (G 14 0))
    module Lower = Sign.Reflect 29 15 3 (snd (fst (Stem.stabilize 14 3))) (At.to-section 14 0)

    abstract
      compare : (f : Stem.Representative 3 0) (g : Stem.Representative 11 0) →
        NuRight.product (class 11 3 g) (class 3 11 f) ≡ A.inv (NuLeft.product (class 3 11 f) (class 11 3 g))
      compare f g = Cut.negative-sign
        (NuRight.evaluate (class 11 3 g) (class 3 11 f) (raise 23 12 3 g) (raise 7 4 21 f)
          (on-class 23 12 3 (from-base 11 3) g) (on-class 7 4 21 (from-base 3 11) f))
        (NuLeft.evaluate (class 3 11 f) (class 11 3 g) (raise 7 4 11 f) (raise 23 12 5 g)
          (on-class 7 4 11 (from-base 3 11) f) (on-class 23 12 5 (from-base 11 3) g))
        (Top.negative-sign 240 refl)
        where
        module Cut = Lower.At 26 18 (raise 23 12 3 g) (raise 7 4 22 f) (raise 7 4 11 f) (raise 23 12 6 g)
        module Top = Sign.Square.Raised 7 4 23 12 f g refl refl refl refl
          (fst (Along.ordinary 7 4 24 f)) (fst (Along.ordinary 7 4 13 f)) refl refl
          (normalize-many 7 4 25 f) (normalize-many 7 4 14 f)

abstract
  nu-sign : (x : fst (G 3 11)) (y : fst (G 11 3)) →
    NuRight.product y x ≡ GroupStr.inv (snd (G 14 0)) (NuLeft.product x y)
  nu-sign = on-pairs 3 11 11 3
    (λ x y → NuRight.product y x ≡ GroupStr.inv (snd (G 14 0)) (NuLeft.product x y))
    (λ _ _ → Quaternion.A.is-set _ _) Quaternion.compare

module SixLeft = Pair 20 28 (S₊∙ 16) (read 6 8 8) (read 8 6 11) (from-base 14 0)
module SixRight = Pair 22 28 (S₊∙ 16) (read 8 6 6) (read 6 8 15) (from-base 14 0)

private
  module Six where
    module A = GroupStr (snd (G 14 0))
    module Lower = Sign.Reflect 29 15 3 (snd (fst (Stem.stabilize 14 3))) (At.to-section 14 0)

    abstract
      compare : (f : Stem.Representative 6 0) (g : Stem.Representative 8 0) →
        SixRight.product (class 8 6 g) (class 6 8 f) ≡ SixLeft.product (class 6 8 f) (class 8 6 g)
      compare f g = Cut.positive
        (SixRight.evaluate (class 8 6 g) (class 6 8 f) (raise 17 9 6 g) (raise 13 7 15 f)
          (on-class 17 9 6 (from-base 8 6) g) (on-class 13 7 15 (from-base 6 8) f))
        (SixLeft.evaluate (class 6 8 f) (class 8 6 g) (raise 13 7 8 f) (raise 17 9 11 g)
          (on-class 13 7 8 (from-base 6 8) f) (on-class 17 9 11 (from-base 8 6) g))
        (Top.positive 308 refl)
        where
        module Cut = Lower.At 23 21 (raise 17 9 6 g) (raise 13 7 16 f) (raise 13 7 8 f) (raise 17 9 12 g)
        module Top = Sign.Square.Raised 13 7 17 9 f g refl refl refl refl
          (fst (Along.ordinary 13 7 18 f)) (fst (Along.ordinary 13 7 10 f)) refl refl
          (normalize-many 13 7 19 f) (normalize-many 13 7 11 f)

abstract
  six-sign : (x : fst (G 6 8)) (y : fst (G 8 6)) →
    SixRight.product y x ≡ SixLeft.product x y
  six-sign = on-pairs 6 8 8 6
    (λ x y → SixRight.product y x ≡ SixLeft.product x y)
    (λ _ _ → Six.A.is-set _ _) Six.compare
