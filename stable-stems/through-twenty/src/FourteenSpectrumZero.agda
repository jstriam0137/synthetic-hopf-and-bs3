{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenSpectrumZero where

-- Zero pairings with two positive degrees and total degree 14.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
open import SpectrumCharts using (G; class; from-base; first; fourth; fifth; sixth; sixth-at-one)
open SpectrumCharts.Products using (image; zero-class)
open import SpectrumPairings using (module Pair; read)
open import StemSeven.Cyclic120 using (module Chart)
import BilinearCalculation
import ThirteenComplete
import TwelfthStable

private
  module One = Chart 1 (G 1 13) (first 13) using (period)
  module Thirteen = Chart 2 (G 13 1) (ThirteenComplete.spectrum 1) using (period)

module By1 = Pair 15 28 (S₊∙ 16) (read 1 13 13) (read 13 1 1) (from-base 14 0)
private module Z1 = BilinearCalculation.For By1.by-right By1.by-left By1.agrees using (consecutive)
abstract
  zero-1 : (x : fst (G 1 13)) (y : fst (G 13 1)) → By1.product x y ≡ zero-class 14 0
  zero-1 x y = Z1.consecutive 2 x y (One.period x) (Thirteen.period y)

module By13 = Pair 27 28 (S₊∙ 16) (read 13 1 1) (read 1 13 25) (from-base 14 0)
private module Z13 = BilinearCalculation.For By13.by-right By13.by-left By13.agrees using (consecutive')
abstract
  zero-13 : (x : fst (G 13 1)) (y : fst (G 1 13)) → By13.product x y ≡ zero-class 14 0
  zero-13 x y = Z13.consecutive' 2 x y (Thirteen.period x) (One.period y)

module By2 = Pair 16 28 (S₊∙ 16) (read 2 12 12) (read 12 2 3) (from-base 14 0)
private module Z2 = BilinearCalculation.For By2.by-right By2.by-left By2.agrees using (zero-right)
abstract
  zero-2 : (x : fst (G 2 12)) (y : fst (G 12 2)) → By2.product x y ≡ zero-class 14 0
  zero-2 = Z2.zero-right (TwelfthStable.section 2)

module By12 = Pair 26 28 (S₊∙ 16) (read 12 2 2) (read 2 12 23) (from-base 14 0)
private module Z12 = BilinearCalculation.For By12.by-right By12.by-left By12.agrees using (zero-left)
abstract
  zero-12 : (x : fst (G 12 2)) (y : fst (G 2 12)) → By12.product x y ≡ zero-class 14 0
  zero-12 = Z12.zero-left (TwelfthStable.section 2)

module By4 = Pair 18 28 (S₊∙ 16) (read 4 10 10) (read 10 4 7) (from-base 14 0)
private module Z4 = BilinearCalculation.For By4.by-right By4.by-left By4.agrees using (zero-left)
abstract
  zero-4 : (x : fst (G 4 10)) (y : fst (G 10 4)) → By4.product x y ≡ zero-class 14 0
  zero-4 = Z4.zero-left (fourth 10)

module By10 = Pair 24 28 (S₊∙ 16) (read 10 4 4) (read 4 10 19) (from-base 14 0)
private module Z10 = BilinearCalculation.For By10.by-right By10.by-left By10.agrees using (zero-right)
abstract
  zero-10 : (x : fst (G 10 4)) (y : fst (G 4 10)) → By10.product x y ≡ zero-class 14 0
  zero-10 = Z10.zero-right (fourth 10)

module By5 = Pair 19 28 (S₊∙ 16) (read 5 9 9) (read 9 5 9) (from-base 14 0)
private module Z5 = BilinearCalculation.For By5.by-right By5.by-left By5.agrees using (zero-left)
abstract
  zero-5 : (x : fst (G 5 9)) (y : fst (G 9 5)) → By5.product x y ≡ zero-class 14 0
  zero-5 = Z5.zero-left (fifth 9)

module By9 = Pair 23 28 (S₊∙ 16) (read 9 5 5) (read 5 9 17) (from-base 14 0)
private module Z9 = BilinearCalculation.For By9.by-right By9.by-left By9.agrees using (zero-right)
abstract
  zero-9 : (x : fst (G 9 5)) (y : fst (G 5 9)) → By9.product x y ≡ zero-class 14 0
  zero-9 = Z9.zero-right (fifth 9)

-- The remaining vanishing uses all of π₁₈(S¹⁰), and not only
-- its decomposable subgroup. Factor the sixth-stem generator as ν².
open import Cubical.Foundations.Pointed using (_∘∙_; ∘∙-assoc)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.TwoValues using (module Cyclic)
open import StableStems.SixthProducts using (marked-product)
open import SuspensionComposition using (iterate; raise; module Post)
open import SectionMarkings using (on-classes)
open import ReadSuspensions using (on-map; on-class)
open import LowProducts using (ν; ν²)
open import FourteenSpectrumSigns using (module SixLeft; module SixRight; six-sign)
open import EightThree using (left)
open IsGroupHom

private
  module A = GroupStr (snd (G 14 0))
  module Six = Cyclic 0 (sixth 8) (class 6 8 ν²) (sixth-at-one 8) using (coefficient; expand)
  f = raise 10 7 8 (ν 3)
  h = raise 13 10 8 (ν 6)
  abstract
    factors : fst (fst (read 6 8 8)) (class 6 8 ν²) ≡ ∣ f ∘∙ h ∣₂
    factors = cong (fst (iterate 13 7 8)) (retEq (fst (from-base 6 8)) ∣ ν² ∣₂ ∙ sym marked-product)
      ∙ Post.natural 13 10 7 (ν 3) 8 ∣ ν 6 ∣₂
      ∙ cong (fst (π'∘∙Hom 21 f)) (on-map 13 10 8 (ν 6))

    inside : (g : Stem.Representative 8 0) → ∣ h ∘∙ raise 17 9 12 g ∣₂ ≡ 1π' 30
    inside g = sym (Post.natural 17 9 6 (ν 2) 12 ∣ g ∣₂
      ∙ cong (fst (π'∘∙Hom 29 h)) (on-map 17 9 12 g))
      ∙ cong (fst (iterate 17 6 12)) (left (ν 2) ∣ g ∣₂) ∙ pres1 (snd (iterate 17 6 12))

    vanish : (y : fst (G 8 6)) → SixLeft.product (class 6 8 ν²) y ≡ A.1g
    vanish = on-classes 8 6 (λ y → SixLeft.product (class 6 8 ν²) y ≡ A.1g)
      (λ _ → A.is-set _ _) λ g →
      SixLeft.evaluate (class 6 8 ν²) (class 8 6 g) (f ∘∙ h) (raise 17 9 11 g)
        factors (on-class 17 9 11 (from-base 8 6) g)
      ∙ cong (image 14 0) (cong ∣_∣₂ (∘∙-assoc f h (raise 17 9 12 g))
        ∙ cong (fst (π'∘∙Hom 29 f)) (inside g) ∙ pres1 (snd (π'∘∙Hom 29 f)))
      ∙ pres1 (snd (from-base 14 0))

abstract
  zero-6 : (x : fst (G 6 8)) (y : fst (G 8 6)) → SixLeft.product x y ≡ A.1g
  zero-6 x y = let n = pos (Six.coefficient x) in
    cong (fst (SixLeft.by-right y)) (Six.expand x)
    ∙ homPresℤ· (SixLeft.by-right y) (class 6 8 ν²) n
    ∙ cong (n ℤ[ G 14 0 ]·_) (vanish y) ∙ rUnitℤ· (G 14 0) n

  zero-8 : (x : fst (G 8 6)) (y : fst (G 6 8)) → SixRight.product x y ≡ A.1g
  zero-8 x y = six-sign y x ∙ zero-6 y x
