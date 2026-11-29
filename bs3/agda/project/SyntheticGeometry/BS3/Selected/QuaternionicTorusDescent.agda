{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Selected.QuaternionicTorusDescent where

-- Original torus descent, with the common endpoint retained.  The
-- actual selected product and Hopf map are used throughout.  A reading
-- of the phase fibers into paths is the explicit original input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙; ptSn)
open import SyntheticGeometry.BS3.Selected.HopfStage using (sphere3-multiply)
import SyntheticGeometry.BS3.Selected.SuspendedComplexHopf as Hopf
import SyntheticGeometry.BS3.Selected.ProjectiveComparison as Comparison
import SyntheticGeometry.BS3.Selected.QuaternionicTorusAction as Actual

private
  cancel-endpoint : ∀ {ℓ} {V : Type ℓ} {b z : V}
    (w : b ≡ b) (p q : b ≡ z) (r : z ≡ b)
    → (sym w ∙ (p ∙ r)) ∙ sym (q ∙ r) ≡ (sym w ∙ p) ∙ sym q
  cancel-endpoint {V = V} {z = z} w p q r = J
    (λ b r → (w : b ≡ b) (p q : b ≡ z)
      → (sym w ∙ (p ∙ r)) ∙ sym (q ∙ r) ≡ (sym w ∙ p) ∙ sym q)
    (λ w p q → cong₂ (λ p q → (sym w ∙ p) ∙ sym q)
      (sym (rUnit p)) (sym (rUnit q))) r w p q

  rotate-square : ∀ {ℓ} {V : Type ℓ} {v w z : V}
    (p : v ≡ w) (q : w ≡ z) (r : v ≡ z)
    → ((sym p ∙ r) ∙ sym q) ∙ ((sym p ∙ r) ∙ sym q) ≡ refl
    → (sym (p ∙ q) ∙ r) ∙ (sym (p ∙ q) ∙ r) ≡ refl
  rotate-square {V = V} {v = v} p q r = J
    (λ w p → (z : V) (q : w ≡ z) (r : v ≡ z)
      → ((sym p ∙ r) ∙ sym q) ∙ ((sym p ∙ r) ∙ sym q) ≡ refl
      → (sym (p ∙ q) ∙ r) ∙ (sym (p ∙ q) ∙ r) ≡ refl)
    (λ z q r → J
      (λ z q → (r : v ≡ z)
        → ((refl ∙ r) ∙ sym q) ∙ ((refl ∙ r) ∙ sym q) ≡ refl
        → (sym (refl ∙ q) ∙ r) ∙ (sym (refl ∙ q) ∙ r) ≡ refl)
      (λ r h → cong₂ _∙_ (direct r) (direct r)
        ∙ sym (cong₂ _∙_ (middle r) (middle r)) ∙ h) q r) p _ q r
    where
    middle : (r : v ≡ v) → (refl ∙ r) ∙ refl ≡ r
    middle r = cong (_∙ refl) (sym (lUnit r)) ∙ sym (rUnit r)
    direct : (r : v ≡ v) → sym (refl ∙ refl) ∙ r ≡ r
    direct r = cong (_∙ r) (cong sym (sym (rUnit refl))) ∙ sym (lUnit r)

module Square {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B)
  (D : S₊ 3 → S₊ 2 → typ (Ω B))
  (factor : (a x : S₊ 3)
    → Comparison.Comparison.middle-difference B e a x ≡ D a (Hopf.sphere-eta .fst x)) where

  open Comparison.Comparison B e using (middle-difference; middle-unit)
  at-north : (a : S₊ 3) → D a (ptSn 2) ≡ refl
  at-north a = sym (cong (D a) (Hopf.sphere-eta .snd))
    ∙ sym (factor a (ptSn 3)) ∙ middle-unit a

  middle-square : (a x : S₊ 3)
    → middle-difference a x ∙ middle-difference a x ≡ refl
  middle-square a x = cong₂ _∙_ (factor a x) (factor a x)
    ∙ Hopf.sphere-pullback-square B D at-north a x

  difference : S₊ 3 → S₊ 3 → typ (Ω B)
  difference a x = sym (e .fst .fst a ∙ e .fst .fst x)
    ∙ e .fst .fst (sphere3-multiply a x)

  square : (a x : S₊ 3) → difference a x ∙ difference a x ≡ refl
  square a x = rotate-square (e .fst .fst a) (e .fst .fst x)
    (e .fst .fst (sphere3-multiply a x)) (middle-square a x)

module Descent {ℓ ℓK ℓJ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B)
  {K : Type ℓK} (origin : K) (t : K → typ B) (base : t origin ≡ pt B)
  (J : K → Type ℓJ) (read : (k : K) → J k → pt B ≡ t k)
  (coord : S₊ 3 → J origin)
  (read-at : (x : S₊ 3) → read origin (coord x) ∙ base ≡ e .fst .fst x)
  (left-action : (a : S₊ 3) (k : K) → J k → J k)
  (action-at : (a x : S₊ 3) → left-action a origin (coord x) ≡ coord (sphere3-multiply a x))
  (surface : Σ K J ≃ S₊ 2)
  (projection-at : (x : S₊ 3) → surface .fst (origin , coord x) ≡ Hopf.sphere-eta .fst x) where

  open Comparison.Comparison B e using (middle-difference)

  on-total : S₊ 3 → Σ K J → typ (Ω B)
  on-total a (k , u) = (sym (e .fst .fst a) ∙ read k (left-action a k u)) ∙ sym (read k u)

  on-sphere : S₊ 3 → S₊ 2 → typ (Ω B)
  on-sphere a s = on-total a (invEq surface s)

  factor : (a x : S₊ 3) → middle-difference a x ≡ on-sphere a (Hopf.sphere-eta .fst x)
  factor a x = cong₂ (λ p q → (sym (e .fst .fst a) ∙ p) ∙ sym q)
      (sym (read-at (sphere3-multiply a x))) (sym (read-at x))
    ∙ cancel-endpoint (e .fst .fst a) (read origin (coord (sphere3-multiply a x)))
      (read origin (coord x)) base
    ∙ cong (λ u → (sym (e .fst .fst a) ∙ read origin u) ∙ sym (read origin (coord x)))
      (sym (action-at a x))
    ∙ sym (cong (on-total a)
      (cong (invEq surface) (sym (projection-at x)) ∙ retEq surface (origin , coord x)))

  open Square B e on-sphere factor public using (middle-square; difference; square)

-- The phase family, product action, surface and projection are produced
-- by the retained selected construction.  Only its path reading and
-- original calibration are parameters of this specialized interface.
module Selected {ℓ : Level} (B : Pointed ℓ) (e : S₊∙ 3 ≃∙ Ω B)
  (t : Actual.K → typ B) (base : t Actual.point ≡ pt B)
  (read : (k : Actual.K) → Actual.Fiber k → pt B ≡ t k)
  (read-at : (x : S₊ 3)
    → read Actual.point (Actual.coordinate x) ∙ base ≡ e .fst .fst x) where

  open Descent B e Actual.point t base Actual.Fiber read Actual.coordinate read-at
    Actual.left-action Actual.action-at Actual.surface Actual.projection-at public
    using (on-total; on-sphere; factor; middle-square; difference; square)
