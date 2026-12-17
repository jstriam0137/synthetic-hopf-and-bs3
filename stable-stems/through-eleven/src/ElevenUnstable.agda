{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenUnstable where

-- The two remaining groups on the eleventh diagonal.
-- Stabilization on the 2-primary part has kernel C₂ × C₂.
-- Its image consists of the even residues in C₈ and admits a section.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (isInIm; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import ThreeByThree using (Period)
open import PrimaryProjection using (Source)
open import PrimaryImage using (V)
open import ElevenStability using (Stable)
open import ThirdAxes using (up)
open import ThirdSection using (module A; comm; f)
open import ElevenIntegral using (AtTwo; Three; Four; G; H; on-three; on-four)
import ThirdSection
import ThirdObstruction
import StableParity
import ProductLift
import ElevenLowLift
import ElevenComplete as C
import MuClassification as Mu
import PrimaryCosets
import JamesTest
import StemSeven.RimRunJames as Pairs

module With (c : Mu.Candidate) (u : fst V) (r : PrimaryCosets.Lifts u)
            (h : JamesTest.James) (p : JamesTest.Agreement h)
            (d : C.Candidate) (l : fst Source) (t : Period 8 Source l)
            (v : fst up l ≡ pos 2 ℤ[ Stable ]· fst d) where
  module K = ThirdSection.At c u r h p
  module S = K.Section d l t v

  abstract
    image : (x : fst A.group) → isInIm S.g (fst f x)
    image x = let a = StableParity.At.even d (ThirdObstruction.blocked d) (fst x) (snd x)
              in T.∣ fst a , S.projects (fst a) ∙ snd a ∣₁

  chart : AtTwo
  chart = ProductLift.Split.chart comm f S.s K.k S.si K.ki K.zero K.covers image

abstract
  binary : T.∥ AtTwo ∥₁
  binary = T.rec T.squash₁ (λ c →
    T.rec T.squash₁ (λ { (u , r) →
      T.rec T.squash₁ (λ { (h , p) →
        T.rec T.squash₁ (λ d →
          T.map (λ { (l , t , v) → With.chart c u r h p d l t v })
            (ElevenLowLift.twice d)) C.exists }) Pairs.extension }) PrimaryCosets.exists) Mu.exists

  fourteen-three : T.∥ GroupEquiv Three G ∥₁
  fourteen-three = on-three binary

  fifteen-four : T.∥ GroupEquiv Four H ∥₁
  fifteen-four = on-four binary
