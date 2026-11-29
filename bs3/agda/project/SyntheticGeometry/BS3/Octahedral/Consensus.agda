{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.Consensus where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt; tt*)
import Cubical.Data.Sum as Sum
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
import Cubical.HITs.PropositionalTruncation as PT
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
import SyntheticGeometry.Cellular.CapLabels as C

keep-at : {ℓ ℓV : Level} {S : Type ℓ} {V : Type ℓV}
  (decide : Discrete S) (color : V → C.cap_label S) (s : S) (v : V)
  → C.keep decide color s v ≡ C.keep decide (idfun (C.cap_label S)) s (color v)
keep-at decide color s v with color v
... | inr tt = refl
... | inl t with decide s t
... | yes _ = refl
... | no _ = refl

compatible-prop : {ℓ : Level} {S : Type ℓ} → isSet S → (a b : C.cap_label S) → isProp (C.compatible a b)
compatible-prop setS (inl s) (inl t) = setS s t
compatible-prop setS (inl s) (inr tt) _ _ = refl
compatible-prop setS (inr tt) b _ _ = refl

shared-label : {ℓ : Level} {S : Type ℓ} (a b : C.cap_label S) (s : S)
  → C.compatible (inl s) a → C.compatible (inl s) b → C.compatible a b
shared-label (inl a) (inl b) s p q = sym p ∙ q
shared-label (inl a) (inr tt) s p q = tt*
shared-label (inr tt) b s p q = tt*

module Constant {ℓA ℓS : Level} {A : Type ℓA} {S : Type ℓS}
  (finite : Counted A) (inhabited : PT.∥ A ∥₁) (decide : Discrete S) (f : A → S) where

  Data : Type (ℓ-max ℓA ℓS)
  Data = Σ[ s ∈ S ] ((a : A) → f a ≡ s)

  set-S : isSet S
  set-S = Discrete→isSet decide

  data-prop : isProp Data
  data-prop (s , p) (t , q) = Σ≡Prop (λ u → isPropΠ λ a → set-S (f a) u)
    (PT.rec (set-S s t) (λ a → sym (p a) ∙ q a) inhabited)

  test-at : A → Dec Data
  test-at a₀ = map-decision (λ h → f a₀ , h)
    (λ { (s , h) a → h a ∙ sym (h a₀) })
    (counted-Π finite (λ a → f a ≡ f a₀) (λ a → set-S (f a) (f a₀)) (λ a → decide (f a) (f a₀)))

  test : Dec Data
  test = PT.rec (isPropDec data-prop) test-at inhabited

  value : C.cap_label S
  value with test
  ... | yes (s , p) = inl s
  ... | no _ = inr tt

  member : (a : A) → C.compatible (inl (f a)) value
  member a with test
  ... | yes (s , p) = p a
  ... | no _ = tt*

  all-value : (s : S) → ((a : A) → f a ≡ s) → value ≡ inl s
  all-value s h with test
  ... | yes (t , p) = cong inl (PT.rec (set-S t s) (λ a → sym (p a) ∙ h a) inhabited)
  ... | no n = Empty.rec (n (s , h))

  abstract
    mixed-out : value ≡ inr tt → ¬ Data
    mixed-out p with test
    ... | yes (s , h) = Empty.rec (Sum.⊎Path.inl≢inr s tt p)
    ... | no n = n

    mixed-in : ¬ Data → value ≡ inr tt
    mixed-in n with test
    ... | yes d = Empty.rec (n d)
    ... | no _ = refl

  kept-member : (s : S) (a : A) → f a ≡ s
    → C.keep decide (idfun (C.cap_label S)) s value ≡ true
  kept-member s a h with test
  ... | no _ = refl
  ... | yes (t , p) with decide s t
  ... | yes _ = refl
  ... | no n = Empty.rec (n (sym h ∙ p a))

  omitted-constant : (s t : S) → (s ≡ t → Empty.⊥) → ((a : A) → f a ≡ t)
    → C.keep decide (idfun (C.cap_label S)) s value ≡ false
  omitted-constant s t n h with test
  ... | no not-constant = Empty.rec (not-constant (t , h))
  ... | yes (u , p) with decide s u
  ... | no _ = refl
  ... | yes q = Empty.rec (n (q ∙ PT.rec (set-S u t) (λ a → sym (p a) ∙ h a) inhabited))
