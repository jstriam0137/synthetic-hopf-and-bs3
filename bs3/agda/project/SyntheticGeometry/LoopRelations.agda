{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.LoopRelations where

-- Connected pushouts become simply connected when every compatible
-- pair of groupoid-valued maps kills the vertex loops.  The nullhomotopy
-- includes the complete pushout path coherence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Trunc
open import Cubical.HITs.Truncation using (∥_∥_; ∣_∣ₕ)
open import Cubical.HITs.Pushout
open import Cubical.Homotopy.Connected

mere-path : {ℓ : Level} {A : Type ℓ} → isConnected 2 A
  → (a x : A) → PT.∥ a ≡ x ∥₁
mere-path c a x = Trunc.rec PT.squash₁ PT.∣_∣₁ (isConnectedPath 1 c a x .fst)

null-from-loops : {ℓ ℓ' : Level} {A : Type ℓ} {Z : Type ℓ'}
  → (a : A) → isConnected 2 A → isGroupoid Z → (f : A → Z)
  → ((p : a ≡ a) → cong f p ≡ refl) → (x : A) → f a ≡ f x
null-from-loops a c z f kill x = PT.rec→Set (z _ _) (cong f) same (mere-path c a x)
  where
  same : {x : _} (p q : a ≡ x) → cong f p ≡ cong f q
  same p q = J (λ x q → (p : a ≡ x) → cong f p ≡ cong f q) kill q p

carry-null : {ℓ ℓ' : Level} {A : Type ℓ} {Z : Type ℓ'} {f g : A → Z}
  → ((x : A) → f x ≡ g x) → {a : A} → (p : a ≡ a)
  → cong f p ≡ refl → cong g p ≡ refl
carry-null b p null = subst (λ k → cong k p ≡ refl) (funExt b) null

abstract
  equivalence-detects-killing : {ℓ ℓ' ℓ'' : Level}
    {X : Type ℓ} {Y : Type ℓ'} {Z : Type ℓ''}
    → (e : X ≃ Y) → (x : X) → (g : Y → Z)
    → ((p : x ≡ x) → cong (g ∘ e .fst) p ≡ refl)
    → (q : e .fst x ≡ e .fst x) → cong g q ≡ refl
  equivalence-detects-killing e x g kill q =
    cong (cong g) (sym (secEq (congEquiv {x = x} {y = x} e) q))
    ∙ kill (invEq (congEquiv {x = x} {y = x} e) q)

module PushoutRelations {ℓ : Level} {D L W : Type ℓ}
  (d : D) (l : D → L) (r : D → W)
  (connected-D : isConnected 2 D)
  (connected-L : isConnected 2 L)
  (connected-W : isConnected 2 W)
  (relations : (Z : Type ℓ) → isGroupoid Z
    → (g : L → Z) → (h : W → Z) → ((x : D) → g (l x) ≡ h (r x))
    → (((p : l d ≡ l d) → cong g p ≡ refl)
      × ((p : r d ≡ r d) → cong h p ≡ refl))) where

  module Null (Z : Type ℓ) (groupoid-Z : isGroupoid Z) (f : Pushout l r → Z) where
    private
      g : L → Z
      g = f ∘ inl
      h : W → Z
      h = f ∘ inr
      b : (x : D) → g (l x) ≡ h (r x)
      b x = cong f (push x)
      kills = relations Z groupoid-Z g h b

      left-null : (x : L) → g (l d) ≡ g x
      left-null = null-from-loops (l d) connected-L groupoid-Z g (kills .fst)
      right-null : (y : W) → h (r d) ≡ h y
      right-null = null-from-loops (r d) connected-W groupoid-Z h (kills .snd)

      cross : g (l d) ≡ h (r d)
      cross = (left-null (l d) ∙ b d) ∙ sym (right-null (r d))

      Boundary : D → Type ℓ
      Boundary x = PathP (λ i → g (l d) ≡ f (push x i))
        (left-null (l x)) (cross ∙ right-null (r x))

      boundary-at-origin : Boundary d
      boundary-at-origin = compPathL→PathP
        (sym (lUnit (left-null (l d) ∙ b d))
        ∙ rUnit (left-null (l d) ∙ b d)
        ∙ cong ((left-null (l d) ∙ b d) ∙_) (sym (lCancel (right-null (r d))))
        ∙ assoc (left-null (l d) ∙ b d) (sym (right-null (r d))) (right-null (r d)))

      boundary : (x : D) → Boundary x
      boundary x = PT.rec
        (isOfHLevelPathP' 1 (groupoid-Z _ _) _ _)
        (λ p → subst Boundary p boundary-at-origin) (mere-path connected-D d x)

    null : (x : Pushout l r) → f (inl (l d)) ≡ f x
    null (inl x) = left-null x
    null (inr y) = cross ∙ right-null y
    null (push x i) = boundary x i

  simply-connected : isConnected 3 (Pushout l r)
  simply-connected .fst = ∣ inl (l d) ∣ₕ
  simply-connected .snd = Trunc.elim
    (λ z → isOfHLevelPath 3 (Trunc.isOfHLevelTrunc 3) _ _)
    (Null.null (∥ Pushout l r ∥ 3) (Trunc.isOfHLevelTrunc 3) ∣_∣ₕ)
