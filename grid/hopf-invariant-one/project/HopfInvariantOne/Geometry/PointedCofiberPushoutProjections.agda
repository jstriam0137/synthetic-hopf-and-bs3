{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.PointedCofiberPushoutProjections where

-- Both projections of the local wedge splitting have explicit formulas
-- on the entire ambient pushout. The two incident glue paths are checked
-- as paths, including the specified factorization homotopy.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.Wedge.Base using (proj⋁ₗ; proj⋁ᵣ)
import HopfInvariantOne.Geometry.PointedCofiberPushoutSplit as Split

module Construction {ℓ : Level} {A B C A' B' C' : Pointed ℓ}
  (f : A →∙ B) (f' : A' →∙ B') (g' : A' →∙ C')
  (a : A →∙ A') (b : B →∙ B') (c : C →∙ C') (t : A' →∙ C)
  (left-square : b ∘∙ f ≡ f' ∘∙ a)
  (factorization : c ∘∙ t ≡ g') where

  module U = Split.Construction f f' g' a b c t left-square factorization

  Left : Pointed ℓ
  Left = cofib∙ (U.M.R.left-cofiber-map .fst)

  Right : Pointed ℓ
  Right = cofib∙ (c .fst)

  private
    left-project : typ U.AmbientTarget → typ Left
    left-project = proj⋁ₗ

    right-project : typ U.AmbientTarget → typ Right
    right-project = proj⋁ᵣ

    wedge-left : typ Left → typ U.AmbientTarget
    wedge-left = inl

    wedge-right : typ Right → typ U.AmbientTarget
    wedge-right = inr

    wedge-glue : Path (typ U.AmbientTarget) (inl (pt Left)) (inr (pt Right))
    wedge-glue = push tt

    left-cone : (x : typ A')
      → Path (typ Left) (inl tt) (inr (inr (f' .fst x)))
    left-cone x = push (inr x)

    right-cone : (x : typ A')
      → Path (typ Right) (inl tt) (inr (c .fst (t .fst x)))
    right-cone x = push (t .fst x)

    right-quotient : typ C' → typ Right
    right-quotient = inr

    null-path : (x : typ A') → Path (typ Right) (inr (g' .fst x)) (inl tt)
    null-path x i = U.right-null i .fst (inr x)

  left-glue : (x : typ A')
    → cong left-project (U.W.normal-glue (inr x)) ≡ sym (left-cone x)
  left-glue x =
    cong-∙ left-project (cong wedge-left (sym (left-cone x)))
      (wedge-glue ∙ cong wedge-right (sym (null-path x)))
    ∙ cong (sym (left-cone x) ∙_)
        (cong-∙ left-project wedge-glue (cong wedge-right (sym (null-path x))))
    ∙ cong (sym (left-cone x) ∙_) (sym (rUnit refl))
    ∙ sym (rUnit (sym (left-cone x)))

  right-glue : (x : typ A')
    → cong right-project (U.W.normal-glue (inr x))
      ≡ right-cone x ∙ cong right-quotient (λ i → factorization i .fst x)
  right-glue x =
    cong-∙ right-project (cong wedge-left (sym (left-cone x)))
      (wedge-glue ∙ cong wedge-right (sym (null-path x)))
    ∙ cong (refl ∙_)
        (cong-∙ right-project wedge-glue (cong wedge-right (sym (null-path x))))
    ∙ sym (lUnit (refl ∙ sym (null-path x)))
    ∙ sym (lUnit (sym (null-path x)))
    ∙ cong sym (U.right-null-codomain x)
    ∙ symDistr (cong right-quotient (λ i → factorization (~ i) .fst x))
        (sym (right-cone x))

  left-ambient : typ U.M.T.P → typ Left
  left-ambient (inl x) = inr (inr x)
  left-ambient (inr x) = inl tt
  left-ambient (push x i) = left-cone x (~ i)

  right-ambient : typ U.M.T.P → typ Right
  right-ambient (inl x) = inl tt
  right-ambient (inr x) = inr x
  right-ambient (push x i) =
    (right-cone x ∙ cong right-quotient (λ k → factorization k .fst x)) i

  private
    normal-left : (x : typ U.M.T.P) → left-project (U.normal-ambient x) ≡ left-ambient x
    normal-left (inl x) = refl
    normal-left (inr x) = refl
    normal-left (push x i) j = left-glue x j i

    normal-right : (x : typ U.M.T.P) → right-project (U.normal-ambient x) ≡ right-ambient x
    normal-right (inl x) = refl
    normal-right (inr x) = refl
    normal-right (push x i) j = right-glue x j i

  left-projection : cofib∙ (U.M.M.map .fst) →∙ Left
  left-projection .fst x = left-project (U.equivalence .fst .fst x)
  left-projection .snd = cong left-project (U.equivalence .snd)

  right-projection : cofib∙ (U.M.M.map .fst) →∙ Right
  right-projection .fst x = right-project (U.equivalence .fst .fst x)
  right-projection .snd = cong right-project (U.equivalence .snd)

  left-normal-form : (x : typ U.M.T.P)
    → left-projection .fst (inr x) ≡ left-ambient x
  left-normal-form x = cong left-project (U.forward-ambient x) ∙ normal-left x

  right-normal-form : (x : typ U.M.T.P)
    → right-projection .fst (inr x) ≡ right-ambient x
  right-normal-form x = cong right-project (U.forward-ambient x) ∙ normal-right x
