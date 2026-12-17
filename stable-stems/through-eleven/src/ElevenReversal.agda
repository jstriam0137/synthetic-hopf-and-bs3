{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenReversal where

-- At 2, compare the two ninth-stem brackets by mapping into S³².
-- The two path-lifting conditions follow from Freudenthal. The
-- middle square commutes by the common action of degree two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StableStems.Range using (module Stem)
open import MarkedSeventh using (seventh-stem)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.Group.Base using (1π')
open import StableStems.ClassicalLow using (first; first-at-one)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import LowProducts using (η)
import MooreToda
import HigherStems.EtaCube as Cube
import SuspensionComposition as Susp
import StemSeven.EtaPre as Pre
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
import TodaReversal
import SphereDual
import NinthStemCandidate as N
import EleventhStemCandidate as E
open import ElevenComparison using (module Reverse; Overlap; module Plane; from-overlap; four)
open import MuProduct using (μη²)

W = S₊∙ 32
module Dual = TodaReversal.Dual W
module Triple = TodaReversal.For N.left N.middle N.right W
module Standard = Triple.Standard (Dual.homogeneous (S₊∙ 11)) (Dual.homogeneous (S₊∙ 18))

bottom : S₊∙ 21 →∙ Dual.Maps (S₊∙ 11)
bottom = SphereDual.Sphere.chart 20 11
middle : S₊∙ 20 →∙ Dual.Maps (S₊∙ 12)
middle = SphereDual.Sphere.chart 19 12
top : S₊∙ 13 →∙ Dual.Maps (S₊∙ 19)
top = SphereDual.Sphere.chart 12 19

module Test = Standard.Test bottom
module Realize = Test.Realization Reverse.outer Reverse.middle E.eta-right middle middle top

EtaSquare SigmaSquare : Type₀
EtaSquare = ∣ Dual.pre N.left ∘∙ bottom ∣₂ ≡ ∣ middle ∘∙ E.eta-right ∣₂
SigmaSquare = ∣ Dual.pre N.right ∘∙ middle ∣₂ ≡ ∣ top ∘∙ Reverse.outer ∣₂

abstract
  degree-square : ∣ Dual.pre N.middle ∘∙ middle ∣₂ ≡ ∣ middle ∘∙ Reverse.middle ∣₂
  degree-square = cong ∣_∣₂ (SphereDual.Degree.commute W 10 19 2 middle)

  reversal : EtaSquare → SigmaSquare → (x : N.Bracket.Classes) → N.Bracket.Member x →
    T.∥ Σ[ y ∈ Reverse.Bracket.Classes ]
      (Reverse.Bracket.Member y × (Test.image x ≡ Realize.evaluate y)) ∥₁
  reversal a b = Realize.reverse a degree-square b
    (SphereDual.lifts 19 10 21 (17 , refl))
    (SphereDual.lifts 12 17 20 (4 , refl))

  faithful : (y z : Reverse.Bracket.Classes) → Realize.evaluate y ≡ Realize.evaluate z → y ≡ z
  faithful y z p = SphereDual.faithful (top ∘∙_)
    (SphereDual.maps-connected 12 17 22 (2 , refl)) y z
    (Test.Out.faithful (ST.map (top ∘∙_) y) (ST.map (top ∘∙_) z) p)

-- On each input the only nonzero class of order two is already
-- identified, so no orientation convention on the charts is needed.
EtaTest SigmaTest : Type₀
EtaTest = ¬ ∣ Dual.pre N.left ∘∙ bottom ∣₂ ≡ 1π' 21
SigmaTest = ¬ ∣ Dual.pre N.right ∘∙ middle ∣₂ ≡ 1π' 20

private
  abstract
    align6 : η 8 ≡ Cube.eta 6
    align6 = refl
    align12 : η 14 ≡ Cube.eta 12
    align12 = cong (Susp.raise 11 10 6) align6
    align : η 17 ≡ E.eta-right
    align = cong (Susp.raise 17 16 3) align12

    eta-values : (a : S₊∙ 21 →∙ S₊∙ 20) → ∣ a ∘∙ degree 20 2 ∣₂ ≡ 1π' 21 →
      (∣ a ∣₂ ≡ 1π' 21) ⊎ (∣ a ∣₂ ≡ ∣ E.eta-right ∣₂)
    eta-values a _ = ℤ/2-elim {A = λ i → fst (fst (first 17)) i ≡ ∣ a ∣₂ →
        (∣ a ∣₂ ≡ 1π' 21) ⊎ (∣ a ∣₂ ≡ ∣ E.eta-right ∣₂)}
      (λ p → inl (sym p ∙ IsGroupHom.pres1 (snd (first 17))))
      (λ p → inr (sym p ∙ first-at-one 17 ∙ cong ∣_∣₂ align))
      (invEq (fst (first 17)) ∣ a ∣₂) (secEq (fst (first 17)) ∣ a ∣₂)

    sigma-values : (a : S₊∙ 20 →∙ S₊∙ 13) → ∣ a ∘∙ degree 19 2 ∣₂ ≡ 1π' 20 →
      (∣ a ∣₂ ≡ 1π' 20) ⊎ (∣ a ∣₂ ≡ ∣ Reverse.outer ∣₂)
    sigma-values a p = Sum.rec inl (λ q → inr (q ∙ cong ∣_∣₂ (Pre.With.to-normal N.right)))
      (MooreToda.Projection.either ∣ a ∣₂ (sym (source-degree 19 2 a) ∙ p))

  module First = SphereDual.Mark 20 2 middle E.eta-right
    (SphereDual.maps-connected 19 10 21 (17 , refl)) eta-values
  module Last = SphereDual.Mark 19 2 top Reverse.outer
    (SphereDual.maps-connected 12 17 20 (4 , refl)) sigma-values

abstract
  eta-square : EtaTest → EtaSquare
  eta-square = First.identify (Dual.pre N.left ∘∙ bottom)
    (SphereDual.period 10 20 2 N.left bottom N.left-zero)

  sigma-square : SigmaTest → SigmaSquare
  sigma-square = Last.identify (Dual.pre N.right ∘∙ middle)
    (SphereDual.period 17 19 2 N.right middle
      (source-degree 18 2 N.right ∙ sym (target-degree N.right-base 2) ∙ N.right-zero))

-- Reverse the pairing to detect precomposition. A null action on the
-- bottom chart would be null on every family of the same dimension,
-- including the transpose of the chart for the complementary sphere.
private
  module Pair = SphereDual.Pairing W
  module OnEta = Pair.Detect {A = S₊∙ 12} bottom (SphereDual.Sphere.chart 10 21)
    (Dual.homogeneous (S₊∙ 20))
    (SphereDual.maps-connected 20 9 21 (19 , refl))
    (SphereDual.maps-connected 10 19 12 (8 , refl))
  module OnSigma = Pair.Detect {A = S₊∙ 19} middle (SphereDual.Sphere.chart 11 20)
    (Dual.homogeneous (S₊∙ 19))
    (SphereDual.maps-connected 19 10 20 (18 , refl))
    (SphereDual.maps-connected 11 18 19 (3 , refl))
  module OnOutput = Pair.Detect {A = S₊∙ 20} bottom (SphereDual.Sphere.chart 10 21)
    (Dual.homogeneous (S₊∙ 20))
    (SphereDual.maps-connected 20 9 21 (19 , refl))
    (SphereDual.maps-connected 10 19 20 (0 , refl))

  seventh = compGroupEquiv (seventh-stem 2) (compGroupEquiv (Stem.step 7 2) (Stem.step 7 3))

  abstract
    eta-nonzero : ¬ ∣ N.left ∣₂ ≡ 1π' 12
    eta-nonzero p = snotz (cong fst (sym (retEq (fst (first 8)) (1 , tt))
      ∙ cong (invEq (fst (first 8))) (first-at-one 8 ∙ p ∙ sym (IsGroupHom.pres1 (snd (first 8))))
      ∙ retEq (fst (first 8)) (0 , tt)))

    sigma-nonzero : ¬ ∣ N.right ∣₂ ≡ 1π' 19
    sigma-nonzero p = snotz (cong fst (sym (retEq (fst seventh) (120 , tt))
      ∙ cong (invEq (fst seventh)) (MooreToda.Projection.at-half
        ∙ cong ∣_∣₂ (Pre.With.to-normal N.right)
        ∙ cong (fst (fst (Stem.step 7 3))) p
        ∙ IsGroupHom.pres1 (snd (Stem.step 7 3)) ∙ sym (IsGroupHom.pres1 (snd seventh)))
      ∙ retEq (fst seventh) (0 , tt)))

abstract
  eta-test : EtaTest
  eta-test = OnEta.nonzero (Dual.homogeneous (S₊∙ 11)) N.left eta-nonzero

  sigma-test : SigmaTest
  sigma-test = OnSigma.nonzero (Dual.homogeneous (S₊∙ 18)) N.right sigma-nonzero

  injective : (x y : N.Bracket.Classes) → Test.image x ≡ Test.image y → x ≡ y
  injective = OnOutput.injective

  zero : Test.image (1π' 20) ≡ Realize.evaluate (1π' 22)
  zero = OnOutput.zero-image (Dual.homogeneous (S₊∙ 19)) ∙ sym
    (cong Test.Out.classes (cong ∣_∣₂ (snd (post∘∙ (S₊∙ 22) top)))
      ∙ cong ∣_∣₂ (Pair.Zero.exchange-zero (S₊∙ 21) (S₊∙ 19)))

  paired : (x : N.Bracket.Classes) → N.Bracket.Member x →
    T.∥ Σ[ y ∈ Reverse.Bracket.Classes ]
      (Reverse.Bracket.Member y × (Test.image x ≡ Realize.evaluate y)) ∥₁
  paired = reversal (eta-square eta-test) (sigma-square sigma-test)

-- The four original values have distinct nonzero images. The plane
-- with last coordinate zero offers only three nonzero places.
import MuClassification as Mu
import FourOverlap as Count

private
  module CountPlane (c : Mu.Candidate) where
    module A = Plane c
    abstract
      common : Overlap
      common = T.map (λ { (b , q , a , p , e) →
        a , p , subst Reverse.Bracket.Member (sym e) q })
        (Count.four-overlap (λ i → Test.image (A.x i)) A.y Realize.evaluate A.P Reverse.Bracket.Member
          (λ i j e → A.inject i j (injective _ _ e))
          (λ i e → A.nonzero i (injective _ _
            (sym e ∙ cong Realize.evaluate A.base ∙ sym zero)))
          (λ i → T.map (λ { (b , q , e) → b , q , sym e }) (paired (A.x i) (A.member i)))
          A.cases)

abstract
  common-member : Overlap
  common-member = T.rec T.squash₁ CountPlane.common Mu.exists

  identity : (c : E.Candidate) → four c ≡ μη²
  identity = from-overlap common-member

  detects : (c : E.Candidate) → (four c ≡ 1π' 24) ≡ (μη² ≡ 1π' 24)
  detects c = cong (_≡ 1π' 24) (identity c)

-- The canonical double and each chosen bracket member give cyclic
-- maps. Their injectivity has the same detector, including after any
-- change of chart to a later sphere or a spectrum truncation.
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; isMono)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MuProduct using (Eleven)
import CyclicTests
import EleventhCoset as Coset
import SpectrumCharts as Spectrum

private
  module Four = CyclicTests.Test 3 (2 , tt) (2 , tt)
  module Eight = CyclicTests.Test 7 (4 , tt) (4 , tt)
  module A = GroupStr (snd Eleven)
  module Double = Generated Eleven Coset.twice-bracket 3 Coset.period

abstract
  canonical : pos 2 ℤ[ Eleven ]· Coset.twice-bracket ≡ μη²
  canonical = T.rec (A.is-set _ _) (λ c →
    cong (pos 2 ℤ[ Eleven ]·_) (Coset.computes c)
      ∙ sym (multiply Eleven (fst c) 2 2) ∙ identity c) E.exists

module Marks {Y : Group₀} (e : GroupEquiv Eleven Y) where
  private
    h = GroupEquiv→GroupHom e
    module B = GroupStr (snd Y)
    abstract
      reflect : (x : fst Eleven) → fst h x ≡ B.1g → x ≡ A.1g
      reflect x p = sym (retEq (fst e) x)
        ∙ cong (invEq (fst e)) (p ∙ sym (IsGroupHom.pres1 (snd h))) ∙ retEq (fst e) _

  double = compGroupHom Double.hom h
  abstract
    one : fst double (1 , tt) ≡ fst h Coset.twice-bracket
    one = cong (fst h) (A.·IdR _)

    two : fst double (2 , tt) ≡ fst h μη²
    two = cong (fst h) canonical

    mono : ¬ (μη² ≡ A.1g) → isMono double
    mono nz = Four.For.mono tt double test test
      where
      test : ¬ (fst double (2 , tt) ≡ B.1g)
      test p = nz (reflect _ (sym two ∙ p))

    detected : isMono double → ¬ (μη² ≡ A.1g)
    detected m p = snotz (cong fst (m {2 , tt} {0 , tt} (two ∙ cong (fst h) p)))

  module With (c : E.Candidate) where
    private module Value = Generated Eleven (fst c) 7 (E.eight c)
    candidate = compGroupHom Value.hom h
    abstract
      at-one : fst candidate (1 , tt) ≡ fst h (fst c)
      at-one = cong (fst h) (A.·IdR _)

      at-two : fst candidate (2 , tt) ≡ fst h Coset.twice-bracket
      at-two = cong (fst h) (sym (Coset.computes c))

      at-four : fst candidate (4 , tt) ≡ fst h μη²
      at-four = cong (fst h) (identity c)

      injects : ¬ (μη² ≡ A.1g) → isMono candidate
      injects nz = Eight.For.mono tt candidate test test
        where
        test : ¬ (fst candidate (4 , tt) ≡ B.1g)
        test p = nz (reflect _ (sym at-four ∙ p))

      detects-order : isMono candidate → ¬ (μη² ≡ A.1g)
      detects-order m p = snotz (cong fst (m {4 , tt} {0 , tt} (at-four ∙ cong (fst h) p)))

module OnSphere (k : ℕ) = Marks (Stem.stabilize 11 k)
module OnSpectrum (k : ℕ) = Marks (Spectrum.from-base 11 k)
