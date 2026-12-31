{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TernaryWhiteheadAxes where

-- Control of the axes for the two sphere products S¹⁰ × S¹⁹ and
-- S¹⁰ × S¹⁰. In degrees 10 and 19 one projection suffices. In
-- degree 25 both restrictions vanish by dimension.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; wedgeconFun)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; lUnitₖ; rUnitₖ)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import ReducedFourthPower as P

A = S₊ 10
B = S₊ 19
a = ptSn 10
b = ptSn 19
K = coHomK 10
L = coHomK 20
u : A → K
u = Tr.∣_∣ₕ

private
  abstract
    axes : (n m : ℕ) {Y : Type₀} (c : isConnected 3 Y)
      (l : isOfHLevel (suc n + suc m) Y) (f g : S₊ (suc n) → S₊ (suc m) → Y) →
      ((x : S₊ (suc n)) → f x (ptSn (suc m)) ≡ g x (ptSn (suc m))) →
      ((y : S₊ (suc m)) → f (ptSn (suc n)) y ≡ g (ptSn (suc n)) y) →
      T.∥ ((x : S₊ (suc n)) (y : S₊ (suc m)) → f x y ≡ g x y) ∥₁
    axes n m c l f g p q = Tr.rec T.squash₁ (λ r → T.∣ wedgeconFun n m
      {A = λ x y → f x y ≡ g x y} (λ _ _ → isOfHLevelPath _ l _ _) q p r ∣₁)
      (fst (isConnectedPath 1 (isConnectedPath 2 c _ _) (p (ptSn (suc n))) (q (ptSn (suc m)))))

    ck : isConnected 3 K
    ck = isConnectedSubtr 3 8 (isConnectedKn 9)

    short : (f : B → K) → f b ≡ u a → (y : B) → f y ≡ u a
    short f p = funExt⁻ (cong fst (isConnected→∙ {A = S₊∙ 19}
      {B = coHomK-ptd 10} 20 0 (sphereConnected 19)
      (isOfHLevelPlus 8 (Tr.isOfHLevelTrunc 12)) (f , p) (const∙ _ _)))

abstract
  linear : (f : A → B → K) → ((x : A) → f x b ≡ u x) →
    T.∥ ((x : A) (y : B) → u x ≡ f x y) ∥₁
  linear f p = axes 9 18 ck (isOfHLevelPlus 17 (Tr.isOfHLevelTrunc 12))
    (λ x y → u x) f (λ x → sym (p x))
    (λ y → sym (short (f a) (p a) y))

  vertical : (v : A → B → 0ₖ 20 ≡ 0ₖ 20) →
    T.∥ ((x : A) (y : B) → v x y ≡ v a y) ∥₁
  vertical v = T.rec T.squash₁ (λ p → axes 9 18 (isConnectedSubtr 3 17 c)
    (isOfHLevelPlus 8 (isOfHLevelPath' 21 (Tr.isOfHLevelTrunc 22) _ _))
    v (λ _ → v a) p (λ _ → refl))
    (Dim.sphere 10 (λ x → v x b ≡ v a b)
      (λ _ → isConnectedSubtr 11 8 (isConnectedPath 19 c _ _)))
    where
    c : isConnected 20 (0ₖ 20 ≡ 0ₖ 20)
    c = isConnectedPath 20 (isConnectedKn 19) (0ₖ 20) (0ₖ 20)

  gap : (f : A → B → typ (Ω P.V)) → T.∥ ((x : A) (y : B) → f x y ≡ refl) ∥₁
  gap f = T.rec T.squash₁ (λ p → T.rec T.squash₁ (axes 9 18 (isConnectedSubtr 3 23 c)
    (isOfHLevelPlus 2 (isOfHLevelPath' 27 (isOfHLevelPath' 28 P.R.level _ _) _ _))
    f (λ _ _ → refl) p)
    (Dim.sphere 19 (λ y → f a y ≡ refl) (λ _ → isConnectedSubtr 20 5 (isConnectedPath 25 c _ _))))
    (Dim.sphere 10 (λ x → f x b ≡ refl) (λ _ → isConnectedSubtr 11 14 (isConnectedPath 25 c _ _)))
    where
    c : isConnected 26 (typ (Ω P.V))
    c = isConnectedPath 26 (isConnectedPath 27 P.R.connected (pt P.R.Y) (pt P.R.Y)) refl refl

  sum : (v : A → A → K) → ((x : A) → v x a ≡ u x) → ((y : A) → v a y ≡ u y) →
    T.∥ ((x y : A) → v x y ≡ (u x +ₖ u y)) ∥₁
  sum v p q = axes 9 9 ck (isOfHLevelPlus 8 (Tr.isOfHLevelTrunc 12))
    v (λ x y → u x +ₖ u y) (λ x → p x ∙ sym (rUnitₖ 10 _))
    (λ y → q y ∙ sym (lUnitₖ 10 _))
