{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SplitHeadConeFaces where

-- The cone on a vertex of the left source arm, after the two actual
-- wedge projections. The nonincident right projection is constant on
-- the entire cone path relative to the indicated endpoint tracks.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
open import Cubical.HITs.Wedge.Base using (proj⋁ₗ; proj⋁ᵣ)
import HopfInvariantOne.Geometry.PointedCofiberPushoutProjections as Proj
import HopfInvariantOne.Geometry.CofiberPushoutConeFaces as Cone

module Construction {ℓ : Level} {A B C A' B' C' : Pointed ℓ}
  (f : A →∙ B) (f' : A' →∙ B') (g' : A' →∙ C')
  (a : A →∙ A') (b : B →∙ B') (c : C →∙ C') (t : A' →∙ C)
  (left-square : b ∘∙ f ≡ f' ∘∙ a)
  (factorization : c ∘∙ t ≡ g') where


  module P = Proj.Construction f f' g' a b c t left-square factorization
  module U = P.U
  module R = U.M.R
  split-left : typ R.Target → typ P.Left
  split-left z = proj⋁ₗ (U.W.equivalence .fst .fst z)
  split-right : typ R.Target → typ P.Right
  split-right z = proj⋁ᵣ (U.W.equivalence .fst .fst z)

  module Head (y : typ B) where
    module H = U.M.LeftFace y
    open H using (src)
    private
      base = R.forward-base
      at-y = R.forward-left (b .fst y)
    left-inner : Path (cofib (b .fst)) (inl tt) (inr (b .fst y))
    left-inner = push y
    left-in : cofib (b .fst) → typ P.Left
    left-in = inr
    left-edge : Path (typ P.Left) (inr (inl tt)) (inr (inr (b .fst y)))
    left-edge = cong left-in left-inner

    incident : PathP (λ s → split-left (base s) ≡ split-left (at-y s))
      (cong (P.left-projection .fst) src) left-edge
    incident s i = split-left (H.face s i)

    nonincident : PathP (λ s → split-right (base s) ≡ split-right (at-y s))
      (cong (P.right-projection .fst) src) refl
    nonincident s i = split-right (H.face s i)
