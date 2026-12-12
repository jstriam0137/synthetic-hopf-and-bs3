{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BoundaryLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

-- The untruncated fold follows the definition of positive integer multiplication.
pinchMultiple : {B : Pointed₀} {n : ℕ} → ℕ → (S₊∙ n →∙ B) → S₊∙ n →∙ B
pinchMultiple zero w = 1Π
pinchMultiple (suc k) w = ∙Π w (pinchMultiple k w)

pinchMultiple-class : {B : Pointed₀} (n k : ℕ) (w : S₊∙ (suc n) →∙ B)
  → (pos k ℤ[ π'Gr n B ]· ST.∣ w ∣₂) ≡ ST.∣ pinchMultiple k w ∣₂
pinchMultiple-class n zero w = refl
pinchMultiple-class n (suc k) w = cong (·π' n ST.∣ w ∣₂) (pinchMultiple-class n k w)

module Lifting {A B : Pointed₀} (f : A →∙ B) (n : ℕ)
               (w : S₊∙ (suc (suc n)) →∙ B) where
  private
    module L = π'LES f
    D = π'Gr (suc n) B
    K = π'Gr n L.fib
    ∂ = L.B→fib n

  multiple : ℕ → S₊∙ (suc (suc n)) →∙ B
  multiple k = pinchMultiple k w

  private
    boundary-of-multiple : (k : ℕ) → fst ∂ ST.∣ multiple k ∣₂
      ≡ (pos k ℤ[ K ]· fst ∂ ST.∣ w ∣₂)
    boundary-of-multiple k = cong (fst ∂) (sym (pinchMultiple-class (suc n) k w)) ∙ homPresℤ· ∂ ST.∣ w ∣₂ (pos k)

  PointedLift : ℕ → Type₀
  PointedLift k = PT.∥ Σ[ h ∈ (S₊∙ (suc (suc n)) →∙ A) ] (f ∘∙ h ≡ multiple k) ∥₁

  Zero : ℕ → Type₀
  Zero k = (pos k ℤ[ K ]· fst ∂ ST.∣ w ∣₂) ≡ 1π' (suc n) {A = L.fib}

  lift→zero : (k : ℕ) → PointedLift k → Zero k
  lift→zero k lifts = sym (boundary-of-multiple k)
    ∙ L.Im-A→B⊂Ker-B→fib n ST.∣ multiple k ∣₂
        (PT.map (λ { (h , p) → ST.∣ h ∣₂ , cong ST.∣_∣₂ p }) lifts)

  zero→lift : (k : ℕ) → Zero k → PointedLift k
  zero→lift k p = PT.rec PT.squash₁ (λ { (x , q) → lift-class x q })
    (L.Ker-B→fib⊂Im-A→B n ST.∣ multiple k ∣₂ (boundary-of-multiple k ∙ p))
    where
    lift-class : (x : π' (suc (suc n)) A) → fst (L.A→B (suc n)) x ≡ ST.∣ multiple k ∣₂ → PointedLift k
    lift-class = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → PT.squash₁)))
      λ h q → PT.map (λ r → h , r) (Iso.fun ST.PathIdTrunc₀Iso q)
