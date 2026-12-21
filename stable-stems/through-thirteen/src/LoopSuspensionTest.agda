{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopSuspensionTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import CellObstruction using (pointed)
import StemSeven.EtaPre as Pre

-- The adjoint of any loop model detects suspended classes.
module At {ℓ : Level} {B : Pointed ℓ} (k : ℕ)
    (e : S₊ (suc k) ≃ typ (Ω B)) where
  u : S₊∙ (suc (suc k)) →∙ B
  fst u north = pt B
  fst u south = pt B
  fst u (merid a i) = fst e a i
  snd u = refl

  module Test (n : ℕ) where
    E = suspMapπ'Hom {A = S₊∙ (suc k)} n
    post = π'∘∙Hom (suc n) u
    private
      abstract
        reflects : (f : S₊∙ (suc n) →∙ S₊∙ (suc k)) →
          (u ∘∙ Pre.With.straight f) ≡ const∙ _ _ → ∣ f ∣₂ ≡ 1π' (suc n)
        reflects f q = pointed f T.∣ fst f a , funExt (λ z →
          sym (retEq e _) ∙ cong (invEq e) (same z) ∙ retEq e _) ∣₁
          where
          a : S₊ (suc n)
          a = ptSn (suc n)
          same : (z : S₊ (suc n)) → fst e (fst f z) ≡ fst e (fst f a)
          same z = subst (λ g → cong g (merid z) ≡ cong g (merid a))
            (sym (cong fst q)) refl

    abstract
      detects : isInjective (compGroupHom E post)
      detects = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
        λ f t → T.rec (S.squash₂ _ _) (reflects f)
          (Iso.fun (S.PathIdTrunc₀Iso {a = u ∘∙ Pre.With.straight f} {b = const∙ _ _})
            (cong (λ g → ∣ u ∘∙ g ∣₂) (Pre.With.to-normal f) ∙ t))
