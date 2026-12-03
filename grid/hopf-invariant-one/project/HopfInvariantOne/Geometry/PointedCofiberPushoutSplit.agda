{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PointedCofiberPushoutSplit where

-- The local splitting applies to the actual pointed pushout functor.
-- Its nontrivial right square is the specified factorization whiskered
-- by the overlap map, with its pointed associator retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_)
import HopfInvariantOne.Geometry.PointedPushoutMapCofiber as Map
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberFactorNull as Null
import HopfInvariantOne.Geometry.PushoutNullArm as Split

module Construction {ℓ : Level} {A B C A' B' C' : Pointed ℓ}
  (f : A →∙ B) (f' : A' →∙ B') (g' : A' →∙ C')
  (a : A →∙ A') (b : B →∙ B') (c : C →∙ C') (t : A' →∙ C)
  (left-square : b ∘∙ f ≡ f' ∘∙ a)
  (factorization : c ∘∙ t ≡ g') where

  right-square : c ∘∙ (t ∘∙ a) ≡ g' ∘∙ a
  right-square = sym (∘∙-assoc c t a) ∙ cong (_∘∙ a) factorization

  module M = Map.Construction f (t ∘∙ a) f' g' a b c left-square right-square

  right-square-point : (x : typ A)
    → (λ i → right-square i .fst x)
      ≡ (λ i → factorization i .fst (a .fst x))
  right-square-point x =
    cong-∙ (λ q → q .fst x) (sym (∘∙-assoc c t a)) (cong (_∘∙ a) factorization)
    ∙ sym (lUnit (λ i → factorization i .fst (a .fst x)))

  private
    square-normalization : M.R.right-cofiber-map
      ≡ Cof.cofiber-map∙ (a .fst) (c .fst) ((t ∘∙ a) .fst) (g' .fst)
          (λ x i → factorization (~ i) .fst (a .fst x))
    square-normalization =
      cong (Cof.cofiber-map∙ (a .fst) (c .fst) ((t ∘∙ a) .fst) (g' .fst))
      (funExt λ x → cong sym (right-square-point x))

    factor-null = Null.Construction.factor-homotopy-null (a .fst) (c .fst) (t .fst)
      (g' .fst) (cong fst factorization)

    target-quotient : typ C' → typ (cofib∙ (c .fst))
    target-quotient = inr

    target-cone : (x : typ C)
      → Path (typ (cofib∙ (c .fst))) (inl _) (inr (c .fst x))
    target-cone = push

  right-null : M.R.right-cofiber-map ≡ const∙ (cofib∙ (a .fst)) (cofib∙ (c .fst))
  right-null = square-normalization ∙ factor-null

  right-null-codomain : (x : typ A')
    → (λ i → right-null i .fst (inr x))
      ≡ cong target-quotient (λ i → factorization (~ i) .fst x)
          ∙ sym (target-cone (t .fst x))
  right-null-codomain x =
    cong-∙ (λ q → q .fst (inr x)) square-normalization factor-null
    ∙ sym (lUnit (λ i → factor-null i .fst (inr x)))
    ∙ Null.Construction.factor-homotopy-codomain (a .fst) (c .fst) (t .fst)
        (g' .fst) (cong fst factorization) x

  module W = Split.Construction M.R.left-cofiber-map M.R.right-cofiber-map right-null

  equivalence : cofib∙ (M.M.map .fst)
    ≃∙ (cofib∙ (M.R.left-cofiber-map .fst) ⋁∙ₗ cofib∙ (c .fst))
  equivalence = compEquiv∙ M.equivalence W.equivalence

  AmbientTarget : Pointed ℓ
  AmbientTarget = cofib∙ (M.R.left-cofiber-map .fst) ⋁∙ₗ cofib∙ (c .fst)

  normal-ambient : typ M.T.P → typ AmbientTarget
  normal-ambient (inl x) = inl (inr (inr x))
  normal-ambient (inr x) = inr (inr x)
  normal-ambient (push x i) = W.normal-glue (inr x) i

  private
    split-ambient : (x : typ M.T.P)
      → W.equivalence .fst .fst (M.R.ambient x) ≡ normal-ambient x
    split-ambient (inl x) = refl
    split-ambient (inr x) = refl
    split-ambient (push x i) j = W.forward-glue (inr x) j i

  forward-ambient : (x : typ M.T.P)
    → equivalence .fst .fst (inr x) ≡ normal-ambient x
  forward-ambient x = cong (W.equivalence .fst .fst) (M.forward-ambient x)
    ∙ split-ambient x
