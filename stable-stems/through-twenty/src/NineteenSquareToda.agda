{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSquareToda where

-- Slide the coefficient of 120σ into the middle. Comparing with
-- ν₁₁⟨ν₁₄,240,σ₁₇⟩ then excludes a κ-coordinate. Before sliding, the
-- shuffle bounds the period by two, hence only 0 and 8σ² can occur.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.Third using (third-stem)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSixth using (sixth-stem)
open import LowProducts using (ν)
open import HigherStems.ScalarComposition using (source-degree)
open import ThreeByThree using (Period)
open import NineteenSquareLine using (Bit; A₁₁; test; mid; by-nu; by-sigma; involution)
open import NineteenMuInputs using (d; t; g; period; tail)
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import NuEightAction
import TodaCoset
import TodaLifting
import TodaPeriodTest
open ST using (∣_∣₂)
open IsGroupHom

a = ν 6 ∘∙ ν 9
module Short = Toda.Bracket a d g
post = π'∘∙Hom 24 a

private
  module Q = TodaPeriodTest.At a d g 2 (isConnectedSubtr 3 9 (sphereConnected 11)) period
    using (multiple)
  module Slide = TodaLifting.Right a d t (σ 8) using (member)
  module Compare = Natural.Post (ν 6) (ν 9) (d ∘∙ t) (σ 8) using (module Source; candidate)
  module J = TodaCoset.For a (d ∘∙ t) (σ 8) using (module Read)
  R = Stem.G 8 7
  V = Stem.G 3 9
  E = Stem.stabilize 8 7
  abstract
    inner : (x : fst R) → isInKer (π'∘∙Hom 24 (ν 9)) x
    inner x = cong (fst (π'∘∙Hom 24 (ν 9))) (sym (secEq (fst E) x))
      ∙ NuEightAction.Nine.suspended 7 (ν 2) (invEq (fst E) x)

    left : ∣ ν 9 ∘∙ (d ∘∙ t) ∣₂ ≡ 1π' 17
    left = cong ∣_∣₂ (sym (∘∙-assoc (ν 9) d t))
      ∙ source-degree 16 120 (ν 9 ∘∙ d)
      ∙ cong (pos 120 ℤ[ V ]·_) (source-degree 16 2 (ν 9))
      ∙ sym (multiply V ∣ ν 9 ∣₂ 120 2)
      ∙ multiply V ∣ ν 9 ∣₂ 10 24
      ∙ cong (pos 10 ℤ[ V ]·_) (Chart.period 23 V (third-stem 9) ∣ ν 9 ∣₂)
      ∙ rUnitℤ· V (pos 10)

    right : ∣ (d ∘∙ t) ∘∙ σ 8 ∣₂ ≡ 1π' 24
    right = cong ∣_∣₂ (∘∙-assoc d t (σ 8)) ∙ tail

abstract
  exists : T.∥ Short.Candidate ∥₁
  exists = Short.from-null-classes
    (source-degree 16 2 a ∙ Chart.period 1 _ (sixth-stem 3) ∣ a ∣₂) tail

  vanishes : (x : fst R) → isInKer post x
  vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ∣_∣₂ (∘∙-assoc (ν 6) (ν 9) u)
    ∙ cong (fst (π'∘∙Hom 24 (ν 6))) (inner ∣ u ∣₂) ∙ pres1 (snd (π'∘∙Hom 24 (ν 6)))

private
  module Read = J.Read test by-sigma (λ x → cong (fst test) (vanishes x) ∙ pres1 (snd test))
    using (independent)
  abstract
    zero : (x : fst A₁₁) → Short.Member x → isInKer test x
    zero x b = T.rec (GroupStr.is-set (snd Bit) _ _) (λ c →
      Read.independent (x , Slide.member x b) (Compare.candidate c)
      ∙ by-nu (fst c)) (Compare.Source.from-null-classes left right)

    twice : (x : fst A₁₁) → Short.Member x → Period 2 A₁₁ x
    twice x b = T.rec (ST.squash₂ _ _) (λ { (v , p) → sym p ∙ vanishes v }) (Q.multiple x b)

abstract
  values : (x : fst A₁₁) → Short.Member x → (x ≡ 1π' 25) ⊎ (x ≡ mid)
  values x b = involution x (zero x b) (twice x b)
