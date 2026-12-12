{-# OPTIONS --safe --cubical --guardedness #-}
module MixedSlant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Foundations.GroupoidLaws using (rCancel; rUnit)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (IsoΩSphereMap)
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
import Cubical.ZCohomology.Groups.SphereProduct as Product

L = Ω (S₊∙ 5)
W = Ω (Ω L)
private
  p = ptSn 2
  chart = IsoΩSphereMap {A = L} 2

-- a is the residual parameter. Normalization uses right division in ΩS⁵.
slice : {ℓ : Level} {X : Type ℓ} → (X × S₊ 2 → typ L) → X → S₊∙ 2 →∙ L
slice f a = (λ s → f (a , s) ∙ sym (f (a , p))) , rCancel (f (a , p))

opaque
  mixedVariation : {ℓ : Level} {X : Type ℓ} → (X × S₊ 2 → typ L) → X → typ W
  mixedVariation f a = Iso.inv chart (slice f a)

  -- Restricting the first variable preserves each normalized slice.
  mixedVariation-precompose : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'}
    (f : X × S₊ 2 → typ L) (h : Y → X) (a : Y) →
    mixedVariation f (h a) ≡ mixedVariation (λ z → f (h (fst z) , snd z)) a
  mixedVariation-precompose f h a = refl

-- Pointwise version of the inverse of the library sphere-product isomorphism,
-- with its suspension variable in the first position.
read₄ : (S₊ 2 → coHomK 4) → coHomK 2
read₄ h = Product.Hⁿ-Sⁿ→Hⁿ-S¹×Sⁿ 1
  (Product.↓Sⁿ×Sᵐ→Kₙ₊ₘ 0 1 (λ s _ → h s)) p

opaque
  slantClass : (typ L → coHomK 4) → typ W → coHomK 2
  slantClass φ t = read₄ (λ s → φ (fst (Iso.fun chart t) s))

private
  path₁ : {ℓ : Level} {A : Type ℓ} → isConnected 2 A →
    (x y : A) → PT.∥ x ≡ y ∥₁
  path₁ conn x y = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1 conn x y))

  connL : isConnected 5 (typ L)
  connL = isConnectedPath 5 (sphereConnected 5) _ _
  connW : isConnected 3 (typ W)
  connW = isConnectedPath 3 (isConnectedPath 4 connL _ _) _ _
  connMaps : isConnected 2 (S₊∙ 2 →∙ L)
  connMaps = isConnectedRetractFromIso 2 (invIso chart) (isConnectedSubtr 2 1 connW)

  -- The restricted axis is an unpointed sphere map. First supply its
  -- basepoint path, then contract the resulting pointed sphere map.
  axis-null : (h : S₊ 2 → typ L) → PT.∥ h ≡ (λ _ → refl) ∥₁
  axis-null h = PT.rec PT.squash₁
    (λ q → PT.map (cong fst) (path₁ connMaps (h , q) (const∙ (S₊∙ 2) L)))
    (path₁ (isConnectedSubtr 2 3 connL) (h p) refl)

opaque
  unfolding mixedVariation slantClass
  sphere-product-slant : (φ : typ L → coHomK 4) (f : S₊ 2 × S₊ 2 → typ L) →
    ST.∣ (λ a → slantClass φ (mixedVariation f a)) ∣₂ ≡
    Iso.inv (fst Product.H²-S²≅H⁴-S²×S²) ST.∣ (λ z → φ (f (snd z , fst z))) ∣₂
  sphere-product-slant φ f = PT.rec (ST.squash₂ _ _) (λ clear → cong ST.∣_∣₂
    (funExt λ a → cong read₄ (funExt λ s → cong φ
      (cong (λ u → fst u s) (Iso.sec chart (slice f a))
      ∙ cong (f (a , s) ∙_) (cong sym (funExt⁻ clear a)) ∙ sym (rUnit (f (a , s)))))))
    (axis-null (λ a → f (a , p)))
