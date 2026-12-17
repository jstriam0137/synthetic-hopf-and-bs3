{-# OPTIONS --safe --cubical --guardedness #-}
module BinaryCosets where

-- Compare the two cosets relative to a distinguished image of order
-- at most two. The homomorphism detecting the second coset may be
-- taken after projection to another group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

module Test {W V D A R : Group₀} (c : GroupEquiv (ℤGroup/ 2) W)
  (i : GroupHom W V) (j : GroupHom V D) (f : GroupHom V A) (s : GroupHom A R)
  (same : (u v : fst V) → fst j u ≡ fst j v → fst f u ≡ fst f v)
  (killed : (x : fst V) → isInKer s (fst f x))
  (z : fst A) (image : isInKer s z → isInIm f z)
  (miss : (w : fst W) → ¬ (fst f (fst i w) ≡ z)) (u : fst V) where
  private
    module A = GroupStr (snd A)
    module V = GroupStr (snd V)
    module R = GroupStr (snd R)
  ε = fst i (fst (fst c) (1 , tt))
  x = fst f u
  y = fst f ε
  Alternatives = (z ≡ x) ⊎ (z ≡ y A.· x)
  g = compGroupHom i j
  Cases = (v : fst V) → T.∥ isInIm g (fst j v) ⊎ isInIm g (fst j (v V.· V.inv u)) ∥₁
  private
    abstract
      alone : (v : fst V) → fst f v ≡ z → ¬ isInIm g (fst j v)
      alone v p = T.rec Empty.isProp⊥ (λ { (w , t) → miss w (same (fst i w) v t ∙ p) })

      plus : (v w : fst V) → fst f v ≡ z → fst j w ≡ fst j (v V.· V.inv u) →
        z ≡ fst f w A.· x
      plus v w p t = sym p ∙ sym (A.·IdR _) ∙ cong (fst f v A.·_) (sym (A.·InvL x))
        ∙ A.·Assoc _ _ _ ∙ cong (A._· x) (cong (fst f v A.·_) (sym (presinv (snd f) u))
          ∙ sym (pres· (snd f) v (V.inv u)) ∙ sym (same w (v V.· V.inv u) t))

      cases : (w : fst W) → z ≡ fst f (fst i w) A.· x → Alternatives
      cases w eq = at (invEq (fst c) w) (secEq (fst c) w)
        where
        l : GroupHom W A
        l = compGroupHom i f
        at : (a : Fin 2) → fst (fst c) a ≡ w → Alternatives
        at (0 , _) p = inl (eq ∙ cong (A._· x) (cong (fst l) (sym p ∙ pres1 (snd c))
          ∙ pres1 (snd l)) ∙ A.·IdL _)
        at (1 , _) p = inr (eq ∙ cong (A._· x) (cong (fst l) (sym p)))
        at (2 , ())

      forward : Cases → isInKer s z → T.∥ Alternatives ∥₁
      forward split q = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (Sum.rec
        (λ a → Empty.rec (alone v t a))
        (T.map λ { (w , h) → cases w (plus v (fst i w) t h) })) (split v) }) (image q)

  abstract
    criterion : Cases → isInKer s z ≡ T.∥ Alternatives ∥₁
    criterion split = hPropExt (R.is-set _ _) T.squash₁ (forward split) (T.rec (R.is-set _ _)
      (Sum.rec (λ p → cong (fst s) p ∙ killed u)
        (λ p → cong (fst s) (p ∙ sym (pres· (snd f) ε u)) ∙ killed (ε V.· u))))

  module Detect {U : Group₀} (h : GroupHom A U) (b : fst U)
    (value : fst h y ≡ b) (zero : isInKer h z) where
    private module M = GroupStr (snd U)
    Enough = (¬ isInKer h x) × (¬ (fst h x ≡ b))
    abstract
      survives : Cases → M._·_ b b ≡ M.1g → Enough → ¬ isInKer s z
      survives split order (nz , diff) q = T.rec Empty.isProp⊥ (Sum.rec
        (λ e → nz (cong (fst h) (sym e) ∙ zero))
        (λ e → diff (GroupTheory.·CancelL U b
          (cong (M._· fst h x) (sym value) ∙ sym (pres· (snd h) y x)
            ∙ cong (fst h) (sym e) ∙ zero ∙ sym order))))
        (transport (criterion split) q)
