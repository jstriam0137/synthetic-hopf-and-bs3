{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryPlane where

-- An odd operation with null suspension vanishes on the
-- projective plane as soon as its third cross effect vanishes
-- on the loops of the source.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as Jn
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; -ₖ_)
open import Cubical.ZCohomology.Properties using (Kn≃ΩKn+1)
import StemSeven.CompareProjective as C
import StemSeven.ProjectiveNull as N
open import StemSeven.OddPlane using (trivial-at)
open import StemSeven.ReducedPowerLoops using (step)
open import TernaryMiddle using (module At)
open import TernaryBottomTest using (Cubic)

private
  abstract
    uncut : {Y : Type₀} {a b : Y} (p : a ≡ b) (u v : a ≡ a) →
      (sym p ∙∙ u ∙∙ p) ≡ (sym p ∙∙ v ∙∙ p) → u ≡ v
    uncut {a = a} = J (λ b p → (u v : a ≡ a) → (sym p ∙∙ u ∙∙ p) ≡ (sym p ∙∙ v ∙∙ p) → u ≡ v)
      (λ u v q → rUnit u ∙ q ∙ sym (rUnit v))

module Apply (n : ℕ) (T : Pointed₀) (c : isConnected 4 (typ (Ω T))) (e : Cubic T)
  (test : At.Vanish n (Ω (Ω T))) (φ : At.K n →∙ Ω T)
  (odd : (x : typ (At.K n)) → fst φ (-ₖ x) ≡ sym (fst φ x))
  (zero : PT.∥ step (At.d n) φ ≡ const∙ _ _ ∥₁) where
  open At n
  f = fst φ
  p = snd φ
  module F = N.On K f refl
  module P = F.P
  b = 0ₖ (suc d)
  y = f b

  private
    g : typ K → typ (Ω T)
    g x = f (-ₖ x)
    module D = C.On K f g
    u : X → y ≡ y
    u x = cong f (j x)

    abstract
      tests : (z : y ≡ refl) → PT.∥ Vanish ((y ≡ refl) , z) ∥₁
      tests = J (λ v p → (z : y ≡ v) → PT.∥ Vanish ((y ≡ v) , z) ∥₁)
        (λ z → Tr.rec PT.squash₁ (λ a → PT.∣ subst (λ q → Vanish (_ , q)) a
          (subst (λ r → Vanish (Ω (typ (Ω T) , r))) (sym p) test) ∣₁)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPath 3 c y y)) refl z))) p

      loops : PT.∥ ((x : X) → u x ≡ u o) ∥₁
      loops = PT.map (λ h x → uncut p (u x) (u o)
        (cong (λ w → fst w x) h ∙ sym (cong (λ w → fst w o) h))) zero

      first : PT.∥ F.At 1 ∥₁
      first = PT.map (λ h → F.extend 0 (F.begin p)
        (sym (u o) ∙ p , λ t → cong (λ a → sym a ∙ p)
          (cong (cong f) (sym (secEq (Kn≃ΩKn+1 {n = d}) t))
           ∙ h (invEq (Kn≃ΩKn+1 {n = d}) t)))) loops

      next : F.At 1 → PT.∥ F.At 2 ∥₁
      next h = PT.map (λ r w → trivial-at T e (f (fst w))
        (D.compare 1 refl p p h k (λ t → cong (sym p ∙_) (sym (r t))) w ∙ odd (fst w)))
        (JoinEven.invariant (y ≡ refl) tests (F.obstruction 1 h))
        where
        k : (w : P.HP 1) → g (fst w) ≡ refl
        k (x , t) = h ((-ₖ x) , Jn.join→ (cong (-ₖ_ {n = suc d})) (cong (-ₖ_ {n = suc d})) t)

  abstract
    plane : PT.∥ F.At 2 ∥₁
    plane = PT.rec PT.squash₁ next first
