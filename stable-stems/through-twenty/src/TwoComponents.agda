{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwoComponents where

-- An involution on a set with at most two elements is determined
-- by any one fixed point, here applied after taking components.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Pointed using (Pointed₀; pt; typ)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.Path using (compPathr-cancel)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Base using (suc)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
import CancelTurns as D
open D using (_⊕_)

Two : Type₀ → Type₀
Two X = (x y z : X) → PT.∥ (x ≡ y) ⊎ ((x ≡ z) ⊎ (y ≡ z)) ∥₁

private
  binary : {X : Type₀} → X ≃ fst (ℤGroup/ 2) → Two X
  binary {X} e x y z = PT.∣ classify (fst e x) (fst e y) (fst e z) refl refl refl ∣₁
    where
    classify : (a b c : fst (ℤGroup/ 2)) →
      fst e x ≡ a → fst e y ≡ b → fst e z ≡ c →
      (x ≡ y) ⊎ ((x ≡ z) ⊎ (y ≡ z))
    classify (0 , _) (0 , _) _ p q _ = inl (isoFunInjective (equivToIso e) x y (p ∙ sym q))
    classify (1 , _) (1 , _) _ p q _ = inl (isoFunInjective (equivToIso e) x y (p ∙ sym q))
    classify (0 , _) _ (0 , _) p _ r = inr (inl (isoFunInjective (equivToIso e) x z (p ∙ sym r)))
    classify (1 , _) _ (1 , _) p _ r = inr (inl (isoFunInjective (equivToIso e) x z (p ∙ sym r)))
    classify _ (0 , _) (0 , _) _ q r = inr (inr (isoFunInjective (equivToIso e) y z (q ∙ sym r)))
    classify _ (1 , _) (1 , _) _ q r = inr (inr (isoFunInjective (equivToIso e) y z (q ∙ sym r)))
    classify (suc (suc _) , t) _ _ _ _ _ = Empty.rec t
    classify _ (suc (suc _) , t) _ _ _ _ = Empty.rec t
    classify _ _ (suc (suc _) , t) _ _ _ = Empty.rec t

abstract
  from : {X : Type₀} → ST.∥ X ∥₂ ≃ fst (ℤGroup/ 2) → Two X
  from {X} e x y z = PT.rec PT.isPropPropTrunc (λ
    { (inl p) → PT.map inl (Iso.fun ST.PathIdTrunc₀Iso p)
    ; (inr (inl p)) → PT.map (λ q → inr (inl q)) (Iso.fun ST.PathIdTrunc₀Iso p)
    ; (inr (inr p)) → PT.map (λ q → inr (inr q)) (Iso.fun ST.PathIdTrunc₀Iso p) })
    (binary e ST.∣ x ∣₂ ST.∣ y ∣₂ ST.∣ z ∣₂)

  paths : (A : Pointed₀) → isHomogeneous A →
    Two (pt A ≡ pt A) → (x y : typ A) → Two (x ≡ y)
  paths A h s x y p =
    J (λ y p → (q r : x ≡ y) → PT.∥ (p ≡ q) ⊎ ((p ≡ r) ⊎ (q ≡ r)) ∥₁)
      (subst (λ B → Two (pt B ≡ pt B)) (h x) s refl) p

  fixed : {X : Type₀} → Two X →
    (f : X → X) → ((x : X) → f (f x) ≡ x) →
    (x : X) → f x ≡ x → (y : X) → PT.∥ f y ≡ y ∥₁
  fixed s f d x p y = PT.map (λ
    { (inl q) → cong f (sym q) ∙ p ∙ q
    ; (inr (inl q)) → sym q ∙ sym p ∙ cong f q ∙ d y
    ; (inr (inr q)) → sym q })
    (s x y (f y))

  reverse : {X : Type₀} {x y : X} {p : y ≡ x} {q : x ≡ y} →
    q ⊕ p ≡ refl → sym q ≡ p
  reverse {p = p} {q} h =
    cong sym (sym (compPathr-cancel (sym p) q)
      ∙ cong (_∙ sym p) (sym (D.expose q p) ∙ h) ∙ sym (lUnit (sym p)))
