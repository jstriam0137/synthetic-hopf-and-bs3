{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenSixLeft where

-- Normalize the left nullhomotopy of ν₆η₉ by requiring its bracket
-- against degree two to be W₆. This specifies a component uniquely
-- because the precomposition term doubles a torsion-free group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import LowProducts using (ν; η)
open import StableSecond using (second-stem)
open import StableStems.Vanishing using (fifth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.SixRimInjection using (module W)
open import ThreeByThree using (send)
open import SixMooreValue using (module Detect; module Triple)
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
import StemSeven.SixSplit as Split
import TodaTrackObservation
open S using (∣_∣₂)
open IsGroupHom
open Triple using (A; d; module K; module Coset)

private
  half : GroupHom A ℤGroup
  half = (λ x → fst (fst (fst Split.chart) x)) , makeIsGroupHom λ x y → cong fst (pres· (snd Split.chart) x y)
  abstract
    mono : isMono half
    mono {x} {y} p = sym (retEq (fst Split.chart) x) ∙ cong (invEq (fst Split.chart))
      (≡-× p (isContr→isProp (fifth-stem 0) _ _)) ∙ retEq (fst Split.chart) y

    off : (x : fst Coset.R) → isInKer Coset.post x
    off x = Detect.integer half mono 1 (fst Coset.post x) (1π' 11)
      (send {n = 2} Coset.post x (Chart.period 1 _ (second-stem 5) x)
        ∙ sym (rUnitℤ· A (pos 2)))

  module M = TodaTrackObservation.For (ν 1) (η 6) d idGroupHom off
  module L = M.A.L
  Witness = Σ[ c ∈ K.Choices ] K.value c ≡ W.square

  abstract
    unique : (a b : Witness) → ∣ fst (fst a) ∣₂ ≡ ∣ fst (fst b) ∣₂
    unique ((p , u) , e) ((q , v) , t) = T.rec (S.squash₂ _ _) (λ k →
      cong ∣_∣₂ (rUnit p ∙ cong (p ∙_) (sym k)
        ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)))
      (L.null-loop (sym p ∙ q) (Detect.integer half mono 1 ∣ L.map (sym p ∙ q) ∣₂ (1π' 11)
        (sym (ordinary-source-degree 9 2 (L.map (sym p ∙ q))) ∙ M.detect p q u v (e ∙ sym t)
          ∙ sym (rUnitℤ· A (pos 2)))))

component : S.∥ K.LeftNull ∥₂
component = T.rec→Set S.squash₂ (λ c → ∣ fst (fst c) ∣₂) unique Triple.square
