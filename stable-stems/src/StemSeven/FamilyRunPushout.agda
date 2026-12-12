{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.FamilyRunPushout where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
import Cubical.HITs.PropositionalTruncation as T

private
  module FamilyRunInvertible where
    -- In a quasigroup, replacing the product by left division again
    -- gives a quasigroup. Right division gives the missing inverse.
    open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)

    module Both {A : Type₀} (m : A → A → A)
      (l : (x : A) → isEquiv (m x)) (r : (y : A) → isEquiv (λ x → m x y)) where
      L : (x : A) → A ≃ A
      L x = m x , l x
      R : (y : A) → A ≃ A
      R y = (λ x → m x y) , r y
      d : A → A → A
      d x = invEq (L x)

      abstract
        d-left : (x : A) → isEquiv (d x)
        d-left x = snd (invEquiv (L x))

        d-right : (z : A) → isEquiv (λ x → d x z)
        d-right z = isoToIsEquiv (iso (λ x → d x z) (λ y → invEq (R y) z)
          (λ y → cong (invEq (L (invEq (R y) z))) (sym (secEq (R y) z))
            ∙ retEq (L (invEq (R y) z)) y)
          (λ x → cong (invEq (R (d x z))) (sym (secEq (L x) z))
            ∙ retEq (R (d x z)) x))

        solve : (x z : A) → m x (d x z) ≡ z
        solve x = secEq (L x)

    module From {A : Type₀} (a : A) (paths : (x : A) → T.∥ a ≡ x ∥₁)
      (m : A → A → A) (l : (x : A) → m a x ≡ x) (r : (y : A) → m y a ≡ y) where
      abstract
        left : (x : A) → isEquiv (m x)
        left x = T.rec (isPropIsEquiv (m x)) (λ p → subst (λ y → isEquiv (m y)) p
          (subst isEquiv (sym (funExt l)) (idIsEquiv A))) (paths x)

        right : (y : A) → isEquiv (λ x → m x y)
        right y = T.rec (isPropIsEquiv (λ x → m x y)) (λ p → subst (λ z → isEquiv (λ x → m x z)) p
          (subst isEquiv (sym (funExt r)) (idIsEquiv A))) (paths y)
      open Both m left right public

-- The join meridians are multiplication, so the bundle is
-- clutched by left division. Compare both maps on the pushout.
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.HITs.Join using (join; inl; inr; push)
open import Cubical.HITs.Susp using (Susp; north; merid; south)
import Cubical.HITs.Pushout as P
import Hopf.Homotopy.TranslationHopf as H
open FamilyRunInvertible

along : {A B C : Type₀} (k : A ≃ B) (p : B → C) (c : C) →
  fiber (p ∘ fst k) c ≃ fiber p c
along k p c = Σ-cong-equiv-fst {B = λ b → p b ≡ c} k

module Build {A : Type₀} (a : A) (paths : (x : A) → T.∥ a ≡ x ∥₁)
  (m : A → A → A) (l : (x : A) → m a x ≡ x) (r : (y : A) → m y a ≡ y) where
  open From a paths m l r
  module D = H.Invertible (A , a) d d-left d-right
  α = isoToEquiv D.joinIso₁
  β : D.TotalSpaceHopfPush ≃ D.TotalSpace
  β = D.TotalSpaceHopfPush→TotalSpace , D.isEquivTotalSpaceHopfPush→TotalSpace

  direct : join A A → Susp A
  direct (inl _) = north
  direct (inr _) = south
  direct (push x y i) = merid (m x y) i

  square : (w : D.TotalSpaceHopfPush) → direct (fst α w) ≡ fst (fst β w)
  square (P.inl x) = refl
  square (P.inr y) = refl
  square (P.push (x , z) i) j = merid (solve x z j) i

  abstract
    chart : fiber direct north ≃ A
    chart = compEquiv (invEquiv (along α direct north)) (subst
      (λ p → fiber p north ≃ A) (sym (funExt square))
      (compEquiv (along β fst north) (invEquiv (fiberProjEquiv (Susp A) D.family north))))
