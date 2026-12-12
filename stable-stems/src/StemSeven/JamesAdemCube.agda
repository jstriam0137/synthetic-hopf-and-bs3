{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesAdemCube where

-- A factorization of the reduced cube through a primary operation
-- suffices. At the prime three, the prospective instance uses P¹,
-- a signed P¹, and reduction modulo three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws using (leftDistr-⌣ₖ; -Distᵣ; 0ₖ-⌣ₖ)
open import StemSeven.JamesAdemOperation using (Half; OnPairs; Consequence; module Use)
open import StemSeven.JamesAdemObstruction using (Detector; module Test)
open import StemSeven.JamesThirdCell using (Nonzero)
import StemSeven.JamesPairing as X

cube : coHomK 4 → coHomK 12
cube x = x ⌣ₖ (x ⌣ₖ x)

double : coHomK 12 → coHomK 12
double t = t +ₖ t
minus : coHomK 12 → coHomK 12
minus = -ₖ_ {n = 12}
neg : coHomK 8 → coHomK 8
neg = -ₖ_ {n = 8}

abstract
  plus-case : (x : coHomK 4) (y : coHomK 8) → Half x y →
    double (x ⌣ₖ y) ≡ cube x
  plus-case x y h = sym (leftDistr-⌣ₖ 4 8 x y y) ∙ cong (x ⌣ₖ_) (sym h)

  minus-case : (x : coHomK 4) (y : coHomK 8) → Half x (neg y) →
    double (x ⌣ₖ y) ≡ minus (cube x)
  minus-case x y h = sym (leftDistr-⌣ₖ 4 8 x y y)
    ∙ cong (x ⌣ₖ_) (sym (-ₖ^2 {n = 8} (y +ₖ y))
      ∙ cong neg (-distrₖ 8 y y ∙ sym h))
    ∙ sym (-Distᵣ 4 8 x (x ⌣ₖ x))

  zero-cube : cube (0ₖ 4) ≡ 0ₖ 12
  zero-cube = 0ₖ-⌣ₖ 4 8 (0ₖ 4 ⌣ₖ 0ₖ 4)

Detects : {Y : Type₀} → (coHomK 12 → Y) → Type₀
Detects ρ = ((p : S₊ 4 × S₊ 8) → ρ (double (X.cross p)) ≡ ρ (0ₖ 12)) → ⊥

Signed : {Y : Type₀} → (coHomK 12 → Y) → Type₀
Signed ρ = (x : coHomK 12) → ρ x ≡ ρ (0ₖ 12) → ρ (minus x) ≡ ρ (0ₖ 12)

module From (V Y : Type₀) (c : isConnected 7 V) (l : isOfHLevel 10 V)
  (connected : isConnected 11 Y) (φ : coHomK 4 → V) (ψ : V → Y)
  (ρ : coHomK 12 → Y) (pairs : PT.∥ OnPairs φ ∥₁)
  (det : Detects ρ) (sign : Signed ρ) (adem : (x : coHomK 4) → ρ (cube x) ≡ ψ (φ x)) where
  private
    dz : ρ (double (0ₖ 12)) ≡ ρ (0ₖ 12)
    dz = cong ρ (rUnitₖ 12 (0ₖ 12))
    d : Detector
    Detector.Y d = Y
    Detector.conn d = connected
    Detector.ρ d t = ρ (double t)
    Detector.detect d e = det (λ p → e p ∙ dz)
    kill : (x : coHomK 4) → φ x ≡ φ (0ₖ 4) → ρ (cube x) ≡ ρ (0ₖ 12)
    kill x p = adem x ∙ cong ψ p ∙ sym (adem (0ₖ 4)) ∙ cong ρ zero-cube
    law : Consequence φ d
    law x y p (inl h) = cong ρ (plus-case x y h) ∙ kill x p ∙ sym dz
    law x y p (inr h) = cong ρ (minus-case x y h) ∙ sign (cube x) (kill x p) ∙ sym dz
  nonzero : Nonzero
  nonzero = Use.nonzero V c l φ pairs d law
