{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.Polar.LoopLifting where

-- Loop relations for the actual polar frame total.  An oriented map
-- kills its loops in every groupoid; connectedness of its sign
-- classifier then detects all loops of the target frame total.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
import Cubical.Functions.Fibration as Fibration
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ)
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.BS3.ProjectivePlane
open import SyntheticGeometry.BS3.Polar.Base
open import SyntheticGeometry.BS3.Polar.PlaneCofiber using (Marked; marked-contractible)
open import SyntheticGeometry.BS3.Polar.SignDetection

signed-labels-fiber : (T : TwoPointSets) → T .fst ≃ (T ≡ two-point-origin)
signed-labels-fiber T = compEquiv (invEquiv (Fibration.fiberEquiv fst T))
  (compEquiv (Σ-contractFst marked-contractible) (isoToEquiv (iso sym sym (λ _ → refl) (λ _ → refl))))

sign-classifier-connected : {ℓ : Level} {A : Type ℓ} (f : A → TwoPointSets)
  → isConnected 2 (Σ[ a ∈ A ] f a .fst) → isConnectedFun 2 f
sign-classifier-connected f c T = PT.rec isPropIsContr
  (λ e → subst (λ S → isConnected 2 (fiber f S))
    (sym (Σ≡Prop (λ _ → PT.squash₁) (ua e))) at-origin) (T .snd)
  where
  at-origin : isConnected 2 (fiber f two-point-origin)
  at-origin = isConnectedRetractFromIso 2
    (equivToIso (invEquiv (Σ-cong-equiv-snd (λ a → signed-labels-fiber (f a))))) c

ap-from-component : {ℓ ℓ' : Level} {A : Type ℓ} {Z : Type ℓ'}
  → isGroupoid Z → (f : A → Z) → {a : A} {p q : a ≡ a}
  → ∣_∣ₕ {n = 2} p ≡ ∣ q ∣ₕ → cong f p ≡ cong f q
ap-from-component z f = cong (Trunc.rec (z _ _) (cong f))

oriented-map-kills : {ℓ ℓ' : Level} {A : Type ℓ} {Z : Type ℓ'}
  → isGroupoid Z → (u : A → polar-frame-total)
  → ((x : A) → polar-forget-signs (u x) .fst)
  → (g : polar-frame-total → Z) → (a : A) → (p : a ≡ a)
  → cong g (cong u p) ≡ refl
oriented-map-kills z u s g a p = ap-from-component z g
  (polar-loop-equality (u a) (cong u p) refl (cong (cong fst) null))
  where
  choose : _ → Marked
  choose x = polar-forget-signs (u x) , s x

  null : cong choose p ≡ refl
  null = isContr→isOfHLevel 2 marked-contractible (choose a) (choose a) (cong choose p) refl

sign-surjective-kills : {ℓ ℓ' : Level} {A : Type ℓ} {Z : Type ℓ'}
  → isGroupoid Z → (u : A → polar-frame-total)
  → isConnectedFun 2 (polar-forget-signs ∘ u)
  → (g : polar-frame-total → Z) → (a : A)
  → ((p : a ≡ a) → cong g (cong u p) ≡ refl)
  → (q : u a ≡ u a) → cong g q ≡ refl
sign-surjective-kills z u c g a kill q = PT.rec (z _ _ _ _)
  (λ { (p , h) → ap-from-component z g
    (polar-loop-equality (u a) q (cong u p) (sym h)) ∙ kill p })
  (isConnectedSuc→isSurjection (isConnectedCong 1 (polar-forget-signs ∘ u) c)
    (cong polar-forget-signs q))
