{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuadraticFillingChoices where

-- Vary the actual quadratic filling, leaving its stable class fixed.
-- Every possible reading (a bit and a complement on S³) occurs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; ≡-×)
import Cubical.HITs.PropositionalTruncation as T
open import EleventhDescent using (A)
open import ElevenStability using (stabilize)
open import ElevenLowChoices using (FiveChoice)
open import ElevenLiftChoice using (Coordinates; coordinates; equivalence; detects)
open import ElevenEtaComparison using (binary)
open import ElevenEtaIdentity using (generator)
open import ElevenEtaPullback using (chart; relation; module Compatible)
open import ElevenEtaPlane using (r)
open import ElevenToNine using (read)
open import ElevenResidue using (residue)
open import NinthSelector using (outside-prop)
open import JamesFillingAction using (Loop; module Quadratic)
open import JamesFillingImage using (module Second)
import NineSplitting
import ElevenQuadratic as Q
open Q.With using (x; full-order-at-two)

quadratic : Q.Null → Coordinates
quadratic p = fst (fst read (x p)) , binary (x p) (full-order-at-two p)

private
  opaque
    agree : (p : Q.Null) (a : FiveChoice) → fst r (x p) ≡ fst r (fst a) →
      quadratic p ≡ coordinates a
    agree p (y , _) t = ≡-× (cong fst u) (Σ≡Prop outside-prop (cong snd u))
      where
      u : fst read (x p) ≡ fst read y
      u = sym (retEq (fst NineSplitting.stable) (fst read (x p))) ∙
        cong (invEq (fst NineSplitting.stable)) t ∙ retEq (fst NineSplitting.stable) (fst read y)

opaque
  varies : (p : Q.Null) (v : Coordinates) →
    T.∥ Σ[ l ∈ Loop ] (fst stabilize (x (Quadratic.move p l)) ≡ fst stabilize (x p))
      × (quadratic (Quadratic.move p l) ≡ v) ∥₁
  varies p v = T.map adjust (transport (sym (Second.orbit p y)) (cong (fst residue) s))
    where
    a : FiveChoice
    a = invEq equivalence v
    t : fst Compatible.product
    t = (fst stabilize (x p) , fst r (fst a)) , relation (x p)
      ∙ generator (x p) (full-order-at-two p) ∙ sym (generator (fst a) (detects a))
    y : fst A
    y = invEq (fst chart) t
    s : fst stabilize y ≡ fst stabilize (x p)
    s = cong (λ z → fst (fst z)) (secEq (fst chart) t)
    adjust : (Σ[ l ∈ Loop ] x (Quadratic.move p l) ≡ y) →
      Σ[ l ∈ Loop ] (fst stabilize (x (Quadratic.move p l)) ≡ fst stabilize (x p))
        × (quadratic (Quadratic.move p l) ≡ v)
    adjust (l , u) = l , cong (fst stabilize) u ∙ s ,
      agree (Quadratic.move p l) a (cong (fst r) u ∙ cong (λ z → snd (fst z)) (secEq (fst chart) t))
        ∙ secEq equivalence v

  onto : (v : Coordinates) → T.∥ Σ[ p ∈ Q.Null ] quadratic p ≡ v ∥₁
  onto v = T.rec T.squash₁ (λ p → T.map
    (λ { (l , _ , t) → Quadratic.move p l , t }) (varies p v)) Q.inhabited
