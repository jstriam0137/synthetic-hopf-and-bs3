{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenOrderEight where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sum.Base as Sum using ()
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isMono; isInIm; isInKer)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import ThreeByThree using (Period)
open import PrimaryProjection using (Source)
open import PrimaryImage using (E²; primary; exact)
open import EtaTwoStable using (E¹⁰)
open import MuProduct using (Eleven; μη²)
import PrimarySurvival as P
import SixthSquare
import FifthImage
import SixthCriterion
import NineNu
import MuClassification as Mu
import EleventhStemCandidate as E
import ElevenReversal as R
import SpectrumCharts as Spectrum

-- For maps out of S¹⁴ into S³ the stable kernel is already
-- attained after two suspensions. This comparison is integral.
abstract
  reflect : (x : fst Source) → isInKer E¹⁰ x → isInKer E² x
  reflect x p = FifthImage.reflect x (T.rec (S.squash₂ _ _)
    (Sum.rec (λ q → q) (SixthSquare.separate x))
    (transport (SixthCriterion.kernel (fst (iterate 13 2 3) x)) (NineNu.reflect (fst E² x) p)))

  kernel : (x : fst Source) → isInKer E¹⁰ x ≡ isInKer E² x
  kernel x = hPropExt (S.squash₂ _ _) (S.squash₂ _ _) (reflect x)
    (λ p → cong (fst (iterate 15 4 8)) p ∙ IsGroupHom.pres1 (snd (iterate 15 4 8)))

  involutions : (x : fst Source) → Period 2 Source x → isInKer E¹⁰ x ≡ isInIm primary x
  involutions x p = kernel x ∙ exact x p

  separate : (c : Mu.Candidate) → SixthCriterion.At.Separate c
  separate c q = P.At.six c (SixthSquare.separate (SixthCriterion.At.z c) q)

  nonzero : ¬ (μη² ≡ 1π' 24)
  nonzero q = T.rec isProp⊥ (λ c → P.At.sufficient c (separate c) q) Mu.exists

-- The double is independent of the bracket member. Only the
-- choice of an order-eight generator depends on the member.
module Marks {Y : Group₀} (e : GroupEquiv Eleven Y) where
  open R.Marks e public using (double; one; two)
  abstract
    canonical : isMono double
    canonical = R.Marks.mono e nonzero

  module With (c : E.Candidate) where
    open R.Marks.With e c public using (candidate; at-one; at-two; at-four)
    abstract
      order-eight : isMono candidate
      order-eight = R.Marks.With.injects e c nonzero

module OnSphere (k : ℕ) = Marks (Stem.stabilize 11 k)
module OnSpectrum (k : ℕ) = Marks (Spectrum.from-base 11 k)
