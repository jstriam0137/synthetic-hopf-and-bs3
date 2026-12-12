{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunFactor where

-- On an eight-dimensional space the normalized integral class
-- detects maps to the eight-sphere, also for unpointed maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊; ptSn; sphereConnected)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

τ : S₊ 8 → coHomK 8
τ = Tr.∣_∣ₕ

private
  abstract
    unit : isConnectedFun 10 τ
    unit = elim.isConnectedPrecompose τ 10
      (λ F → (λ s → Tr.elim (λ z → F z .snd) s) , λ s → refl)

    realize : (z : coHom 8 (S₊ 8)) →
      T.∥ Σ[ d ∈ (S₊ 8 → S₊ 8) ] ST.∣ τ ∘ d ∣₂ ≡ z ∥₁
    realize = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ s → (λ x → fst (s x)) , cong ST.∣_∣₂ (funExt λ x → snd (s x)))
        (Dim.sphere 8 (λ x → fiber τ (f x)) (λ x → isConnectedSubtr 9 1 (unit (f x))))

    detect : {A : Type₀} → Dim.Dimension ℓ-zero 8 A → (u v : A → S₊ 8) →
      ST.∣ τ ∘ u ∣₂ ≡ ST.∣ τ ∘ v ∣₂ → T.∥ u ≡ v ∥₁
    detect dim u v eq = T.rec T.squash₁ (λ p → T.map (λ s → funExt (λ x → fst (s x)))
      (dim (λ x → fiber (λ (q : u x ≡ v x) → cong τ q) (funExt⁻ p x))
        (λ x → isConnectedCong 9 τ unit {a₀ = u x} {a₁ = v x} (funExt⁻ p x))))
      (Iso.fun (ST.PathIdTrunc₀Iso {a = τ ∘ u} {b = τ ∘ v}) eq)

abstract
  inherit : {A : Type₀} → Dim.Dimension ℓ-zero 8 A → (u f : A → S₊ 8) →
    (z : coHom 8 (S₊ 8)) → ST.∣ τ ∘ u ∣₂ ≡ coHomFun 8 f z →
    (y : S₊ 9 → A) → T.∥ f ∘ y ≡ (λ _ → ptSn 8) ∥₁ →
    T.∥ u ∘ y ≡ (λ _ → ptSn 8) ∥₁
  inherit dim u f z eq y van = T.rec T.squash₁ (λ { (d , p) →
    T.rec T.squash₁ (λ q → T.rec T.squash₁ (λ h → T.map
      (λ r → cong (_∘ y) q ∙ cong (d ∘_) h ∙ funExt (λ _ → r))
      (Dim.inhabited (isConnectedPath 1 (isConnectedSubtr 2 7 (sphereConnected 8))
        (d (ptSn 8)) (ptSn 8)))) van)
      (detect dim u (d ∘ f) (eq ∙ cong (coHomFun 8 f) (sym p))) }) (realize z)

