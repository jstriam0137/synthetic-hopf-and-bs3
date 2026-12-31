{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenFromNine where

-- Propagate a single unstable representative on S⁹ through the
-- octonionic splitting and the Whitehead quotients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; invEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero; fzero≠fone)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·; discreteFin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (isMono; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; isInjective→isMono; compGroupHom; compGroupEquiv; GroupEquivDirProd; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ChosenCharts using (C; _⊕_)
open import MarkedSeventh using (seventh-stem)
open import StemSeven.TorsionTransfer using (inverse)
import StemSeven.CoprimeSplit as CRT
open import FourteenthOctonion using (A₇)
open import FourteenthDescent using (A₈; A₉; module Nine; nine; onto)
open import FourteenOctonionKernel using (σ²₉)
open import FourteenTwelfthSplit using (A₁₀; A₁₁; ten-equiv)
open import FourteenUpperComplete using (passage; twelve-equiv; σ²₁₃)
open import NineWhiteheadCube using (wν²; killed)
open import SevenBinaryBound using (Binary; exponent)
open import NineBinaryInput using (up; injective)
open import NineBinaryChart using (compare; small)
open import CyclicDyadic using (module Powers)
open import DyadicPowers using (dyadic)
open import FourteenBinaryChoice public using (Choice; κ-bit; exists)
import FourteenBinaryChoice as Source
import SevenBinaryChart as Base
import SevenThirdChart
import OctonionicSplitting
import EightFourChart as L
import SixteenFourChart as S
import NineSeparation
import TenBinaryChart as Ten
import SixthChoice
import Cubical.HITs.PropositionalTruncation as T
import FourteenStable as Stable14

-- Conversely, any coordinates on S⁹ let us choose the input by
-- finite search, even if neither of their generators is marked.
abstract
  from-nine : GroupEquiv (C 16 ⊕ C 4) A₉ → Choice
  from-nine e = let
      enum = compEquiv (invEquiv (isoToEquiv (Iso-Fin×Fin-Fin· {16} {4}))) (fst e)
      x , p = SixthChoice.select {n = 64} enum (discreteFin {n = 2}) (fst κ-bit) fone
        (T.map (λ { (v , t) → v , cong (λ z → snd (invEq (fst Stable14.chart) z))
          (t ∙ sym Stable14.kappa) ∙ cong snd (retEq (fst Stable14.chart) (fzero , fone)) })
          (onto Stable14.κ))
    in x , λ q → fzero≠fone {k = 0} (sym q ∙ p)

private
  module Split = CRT.On A₇ (π'-comm 19 {A = S₊∙ 7})
  abstract
    order : dyadic A₉ 1 wν² ≡ 1π' 23
    order = sym (Powers.read A₉ 1 wν²) ∙ Ten.K.period

    separate : ¬ (dyadic A₉ 3 σ²₉ ≡ wν²)
    separate p = NineSeparation.separate (Powers.read A₉ 3 σ²₉ ∙ p)

module From (choice : Choice) where
  module Seven = Source.From choice
  private
    d = GroupEquiv→GroupHom Seven.chart
    g = compGroupHom d up

    abstract
      mono : isMono g
      mono {x} {y} p = sym (retEq (fst Seven.chart) x) ∙ cong (invEq (fst Seven.chart))
        (isInjective→isMono up injective {fst d x} {fst d y} p) ∙ retEq (fst Seven.chart) y

      value : pos 8 ℤ[ A₉ ]· σ²₉ ≡ fst g (pos 4 ℤ[ L.P.C ]· S.a)
      value = compare ∙ cong (fst up)
        (cong (pos 4 ℤ[ Binary ]·_) (sym Seven.first-mark) ∙ sym (homPresℤ· d S.a (pos 4)))

    module Axis = S.At (π'-comm 21 {A = S₊∙ 9}) g mono σ²₉ value

  marked-nine : S.Mark A₉ σ²₉
  marked-nine = Axis.chart small

  twenty-three-nine : GroupEquiv (C 16 ⊕ C 4) A₉
  twenty-three-nine = fst marked-nine

  abstract
    second-nine : fst (fst twenty-three-nine) (fzero , fone) ≡ fst up Seven.second
    second-nine = Axis.U.second ∙ cong (fst up) Seven.second-mark

  private
    module Quotient = Ten.Q.Over (π'-comm 22 {A = S₊∙ 10}) Nine.E nine wν² order
      NineSeparation.live killed (Ten.K.kernel NineSeparation.live) σ²₉ separate
      twenty-three-nine (snd marked-nine) (λ p → snotz (cong (λ v → fst (fst v)) p))

  marked-ten : Ten.Q.Mark A₁₀ Ten.σ²₁₀
  marked-ten = Quotient.result

  twenty-four-ten : GroupEquiv (C 16 ⊕ C 2) A₁₀
  twenty-four-ten = fst marked-ten

  twenty-five-eleven : GroupEquiv (C 16 ⊕ C 2) A₁₁
  twenty-five-eleven = compGroupEquiv twenty-four-ten ten-equiv

  twenty-seven-thirteen : GroupEquiv (C 16 ⊕ C 2) (π'Gr 26 (S₊∙ 13))
  twenty-seven-thirteen = compGroupEquiv twenty-five-eleven passage

  twenty-six-twelve : GroupEquiv (C 12 ⊕ (C 16 ⊕ C 2)) (π'Gr 25 (S₊∙ 12))
  twenty-six-twelve = compGroupEquiv (GroupEquivDirProd idGroupEquiv twenty-seven-thirteen) twelve-equiv

  abstract
    first-eleven : fst (fst twenty-five-eleven) (fone , fzero) ≡ Ten.σ²₁₁
    first-eleven = cong (fst (fst ten-equiv)) (snd marked-ten)

    first-thirteen : fst (fst twenty-seven-thirteen) (fone , fzero) ≡ σ²₁₃
    first-thirteen = cong (fst (fst passage)) first-eleven

  module Integral (odd : GroupEquiv (C 3) SevenThirdChart.Odd) where
    twenty-one-seven : GroupEquiv Base.G₇ A₇
    twenty-one-seven = compGroupEquiv (CRT.product Seven.chart odd)
      (compGroupEquiv (Split.Split.equivalence 8 3 (inverse 8 3 3 1 refl)) (Split.full 24 exponent))

    twenty-two-eight : GroupEquiv Base.G₈ A₈
    twenty-two-eight = compGroupEquiv (CRT.product (seventh-stem 6) twenty-one-seven)
      (OctonionicSplitting.splitting 20)
