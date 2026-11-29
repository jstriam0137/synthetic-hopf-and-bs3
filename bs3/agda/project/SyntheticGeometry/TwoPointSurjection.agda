{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.TwoPointSurjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; not; not≢const; isSetBool)
open import Cubical.Data.Sigma
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Functions.Surjection using (isSurjection)

private
  bool-onto-equiv : (f : Bool → Bool) → isSurjection f → isEquiv f
  bool-onto-equiv f onto .equiv-proof y =
    PT.rec isPropIsContr (λ z → z , fibres-prop y z) (onto y)
    where
    apart : (f true ≡ f false) → Empty.⊥
    apart e = PT.rec Empty.isProp⊥
      (λ { (true , p) → not≢const (f true) (sym p)
         ; (false , p) → not≢const (f true) (sym (e ∙ p)) })
      (onto (not (f true)))

    injective : (x z : Bool) → f x ≡ f z → x ≡ z
    injective true true p = refl
    injective false false p = refl
    injective true false p = Empty.rec (apart p)
    injective false true p = Empty.rec (apart (sym p))

    fibres-prop : (y : Bool) → isProp (fiber f y)
    fibres-prop y (x , p) (z , q) = Σ≡Prop (λ _ → isSetBool _ _)
      (injective x z (p ∙ sym q))

  with-models : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'}
    (ex : X ≃ Bool) (ey : Y ≃ Bool) (f : X → Y)
    → isSurjection f → isEquiv f
  with-models ex ey f onto = rCancelIsEquiv f (invEq ex)
    (lCancelIsEquiv (ey .fst) (f ∘ invEq ex) bool-equiv (ey .snd)) (invEquiv ex .snd)
    where
    h : Bool → Bool
    h = ey .fst ∘ f ∘ invEq ex

    h-onto : isSurjection h
    h-onto b = PT.map
      (λ { (x , p) → ex .fst x ,
        cong (ey .fst) (cong f (retEq ex x) ∙ p) ∙ secEq ey b })
      (onto (invEq ey b))

    bool-equiv : isEquiv h
    bool-equiv = bool-onto-equiv h h-onto

onto-two-equiv : {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'}
  → PT.∥ X ≃ Bool ∥₁ → PT.∥ Y ≃ Bool ∥₁
  → (f : X → Y) → isSurjection f → isEquiv f
onto-two-equiv hx hy f onto = PT.rec (isPropIsEquiv f)
  (λ ex → PT.rec (isPropIsEquiv f) (λ ey → with-models ex ey f onto) hy) hx
