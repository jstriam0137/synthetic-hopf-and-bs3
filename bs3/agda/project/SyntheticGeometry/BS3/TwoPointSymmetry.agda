{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.TwoPointSymmetry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function hiding (flip)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; not; true≢false; false≢true; not≢const)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT

Other : {A : Type} → A → Type
Other {A} x = Σ[ y ∈ A ] (¬ (x ≡ y))

bool-other : (x : Bool) → isContr (Other x)
fst (bool-other false) = true , false≢true
snd (bool-other false) (false , n) = Empty.rec (n refl)
snd (bool-other false) (true , n) = Σ≡Prop (λ _ → isProp¬ _) refl
fst (bool-other true) = false , true≢false
snd (bool-other true) (true , n) = Empty.rec (n refl)
snd (bool-other true) (false , n) = Σ≡Prop (λ _ → isProp¬ _) refl

normalized-other : {A : Type} → A ≃ Bool → (x : A) → isContr (Other x)
normalized-other = EquivJ (λ A e → (x : A) → isContr (Other x)) bool-other

others-contractible : {A : Type} → PT.∥ A ≃ Bool ∥₁ → (x : A) → isContr (Other x)
others-contractible = PT.rec (isPropΠ (λ _ → isPropIsContr)) normalized-other

module Swap (A : Type) (shape : PT.∥ A ≃ Bool ∥₁) where
  opposite : (x : A) → Other x
  opposite x = fst (others-contractible shape x)

  flip : A → A
  flip x = fst (opposite x)

  different : (x : A) → ¬ (x ≡ flip x)
  different x = snd (opposite x)

  involution : (x : A) → flip (flip x) ≡ x
  involution x = cong fst (snd (others-contractible shape (flip x))
    (x , (λ p → different x (sym p))))

  equivalence : A ≃ A
  equivalence = isoToEquiv (iso flip flip involution involution)

  square : compEquiv equivalence equivalence ≡ idEquiv A
  square = equivEq (funExt involution)

flip-bool : (shape : PT.∥ Bool ≃ Bool ∥₁) (x : Bool) → Swap.flip Bool shape x ≡ not x
flip-bool shape x = cong fst (snd (others-contractible shape x)
  (not x , (λ p → not≢const x (sym p))))

flip-natural : {A B : Type} (a : PT.∥ A ≃ Bool ∥₁) (b : PT.∥ B ≃ Bool ∥₁)
  (e : A ≃ B) (x : A) → fst e (Swap.flip A a x) ≡ Swap.flip B b (fst e x)
flip-natural a b e x = sym (cong fst (snd (others-contractible b (fst e x))
  (fst e (Swap.flip _ a x) , (λ p → Swap.different _ a x (sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e (Swap.flip _ a x))))))
