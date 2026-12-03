{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereSmashTwist where

-- Self-smash twist in the actual pointed homotopy classes of sphere
-- maps. Equality on pairs is first suspended, and then desuspended
-- by injectivity of sphere degree, not assumed to detect all smash maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere; invSphere'; invSphere'≡)
open import Cubical.HITs.Sn.Multiplication using (⋀S∙; isEquiv-⋀S; _⌣S_; comm⌣S; -S^; -S^·2)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀comm→∙)
open import Cubical.Data.Nat
open import Cubical.Tactics.NatSolver using (solveℕ!)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SuspendedSmashExt using (suspended-pair-ext)
import HopfInvariantOne.Geometry.SphereTwistDetection as Detect

negative : (n : ℕ) → S₊∙ (suc n) →∙ S₊∙ (suc n)
negative zero = invSphere' , refl
negative (suc n) = invSphere' , refl

negative-computes : (n : ℕ) (x : S₊ (suc n)) → negative n .fst x ≡ invSphere x
negative-computes zero = invSphere'≡
negative-computes (suc n) = invSphere'≡

module At (n : ℕ) where
  d = suc n
  k = n + d
  X = S₊∙ d ⋀∙ S₊∙ d
  S = S₊∙ (suc k)
  orient : X →∙ S
  orient = ⋀S∙ d d
  orientation : X ≃∙ S
  orientation = (orient .fst , isEquiv-⋀S d d) , orient .snd
  twist : X →∙ X
  twist = ⋀comm→∙

  private
    swap : (a b : S₊ d) → (b ⌣S a) ≡ -S^ (d · d) (a ⌣S b)
    swap a b = comm⌣S b a
      ∙ cong (λ e → subst S₊ e (-S^ (d · d) (a ⌣S b))) (isSetℕ _ _ (+-comm d d) refl)
      ∙ transportRefl _

    even-power : (a : ℕ) → d ≡ a + a → d · d ≡ (a · d) + (a · d)
    even-power a H = cong (_· d) H ∙ lemma a d
      where lemma : (a b : ℕ) → (a + a) · b ≡ a · b + a · b
            lemma a b = solveℕ!

    odd-power : (a : ℕ) → d ≡ suc (a + a) → d · d ≡ suc ((a + a · d) + (a + a · d))
    odd-power a H = cong (_· d) H ∙ cong (λ v → v + (a + a) · d) H ∙ lemma a d
      where lemma : (a b : ℕ) → suc (a + a) + (a + a) · b ≡ suc ((a + a · b) + (a + a · b))
            lemma a b = solveℕ!

  even-twist : (a : ℕ) → d ≡ a + a → ST.∣ orient ∘∙ twist ∣₂ ≡ ST.∣ orient ∣₂
  even-twist a H = Detect.Equivalent.detects k X orientation (orient ∘∙ twist) orient
    (suspended-pair-ext (orient ∘∙ twist) orient λ x y → swap x y
      ∙ cong (λ e → -S^ e (x ⌣S y)) (even-power a H) ∙ -S^·2 (a · d) (x ⌣S y))

  odd-twist : (a : ℕ) → d ≡ suc (a + a)
    → ST.∣ orient ∘∙ twist ∣₂ ≡ ST.∣ negative k ∘∙ orient ∣₂
  odd-twist a H = Detect.Equivalent.detects k X orientation (orient ∘∙ twist) (negative k ∘∙ orient)
    (suspended-pair-ext (orient ∘∙ twist) (negative k ∘∙ orient) λ x y → swap x y
      ∙ cong (λ e → -S^ e (x ⌣S y)) (odd-power a H)
      ∙ cong invSphere (-S^·2 (a + a · d) (x ⌣S y)) ∙ sym (negative-computes k (x ⌣S y)))
