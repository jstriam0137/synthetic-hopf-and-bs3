{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianCofiberExcision where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv)
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; cofib∙; inl; inr; push)
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module Upper {ℓ : Level} {A B A′ D : Type ℓ} (f : A → B) (b : B → D) (g : A′ → D)
  (cap : (a : A) → Path (cofib g) (inl tt) (inr (b (f a)))) where
  c = Cof.cofiber-extension f (inl tt) (λ x → inr (b x)) cap
  include : cofib b → cofib c
  include (inl tt) = inl tt
  include (inr d) = inr (inr d)
  include (push x i) = push (inr x) i

-- Quotienting the same domain out of the source and target of b
-- preserves its cofiber. The comparison below is the inclusion of the
-- ambient cells. The deformation is performed in two steps so that on
-- the collapsed side it never depends on the chosen point of A.
module Compose {ℓ : Level} {A B D : Type ℓ} (f : A → B) (b : B → D) where
  open Upper f b (λ a → b (f a)) push public using (include)
  private T = cofib (Upper.c f b (λ a → b (f a)) push)

  private
    back : T → cofib b
    back (inl tt) = inl tt
    back (inr (inl tt)) = inl tt
    back (inr (inr d)) = inr d
    back (inr (push a j)) = push (f a) j
    back (push (inl tt) i) = inl tt
    back (push (inr x) i) = push x i
    back (push (push a j) i) = push (f a) (i ∧ j)

    middle : T → T
    middle (inl tt) = inl tt
    middle (inr (inl tt)) = inl tt
    middle (inr (inr d)) = inr (inr d)
    middle (inr (push a j)) = push (push a j) j
    middle (push (inl tt) i) = inl tt
    middle (push (inr x) i) = push (inr x) i
    middle (push (push a j) i) = push (push a j) (i ∧ j)

    first : (x : T) → include (back x) ≡ middle x
    first (inl tt) = refl
    first (inr (inl tt)) = refl
    first (inr (inr d)) = refl
    first (inr (push a j)) t = push (push a (j ∨ ~ t)) j
    first (push (inl tt) i) = refl
    first (push (inr x) i) = refl
    first (push (push a j) i) t = push (push a (j ∨ ~ t)) (i ∧ j)

    second : (x : T) → middle x ≡ x
    second (inl tt) = refl
    second (inr (inl tt)) t = push (inl tt) t
    second (inr (inr d)) = refl
    second (inr (push a j)) t = push (push a j) (j ∨ t)
    second (push (inl tt) i) t = push (inl tt) (i ∧ t)
    second (push (inr x) i) = refl
    second (push (push a j) i) t = push (push a j) (i ∧ (j ∨ t))

  ambient-iso : Iso (cofib b) T
  Iso.fun ambient-iso = include
  Iso.inv ambient-iso = back
  Iso.sec ambient-iso x = first x ∙ second x
  Iso.ret ambient-iso (inl tt) = refl
  Iso.ret ambient-iso (inr d) = refl
  Iso.ret ambient-iso (push x i) = refl

module Square {ℓ : Level} {B D A′ : Type ℓ} (b : B → D) where
  private
    motive : (A : Type ℓ) → A ≃ A′ → Type ℓ
    motive A e = (f : A → B) (g : A′ → D)
      (s : (x : A) → b (f x) ≡ g (e .fst x)) →
      isEquiv (Upper.include f b g (λ x → push (e .fst x) ∙ cong inr (sym (s x))))

    plain : (f : A′ → B) → isEquiv (Upper.include f b (λ x → b (f x)) (λ x → push x ∙ refl))
    plain f = subst (λ q → isEquiv (Upper.include f b (λ x → b (f x)) q))
      (funExt λ x → rUnit (push x)) (isoToIsEquiv (Compose.ambient-iso f b))

  excise : {A : Type ℓ} (e : A ≃ A′) → motive A e
  excise = EquivJ motive (λ f g s → J (λ g p →
    isEquiv (Upper.include f b g (λ x → push x ∙ cong inr (sym (funExt⁻ p x))))) (plain f) (funExt s))
