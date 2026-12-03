{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCofiberArmSecond where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.IteratedCofiberArmMaps as Arms

module At {ℓ : Level} {A B C D : Type ℓ}
  (f : A → B) (g : A → C) (u : B → D) (v : C → D)
  (square : (a : A) → u (f a) ≡ v (g a)) where
  open Arms.At f g u v square using (module V; module O; lift-arm; outer)

  private
    second-face : (b : B) → PathP
      (λ s → V.cone-base s ≡ V.comparison-ambient (u b) s)
      (cong (V.comparison .fst) (push (inr b) ∙ refl)) (V.RightCone.normal b)
    second-face b = subst (λ q → PathP (λ s → V.cone-base s ≡ V.comparison-ambient (u b) s)
      (cong (V.comparison .fst) q) (V.RightCone.normal b)) (rUnit (push (inr b))) (V.RightCone.face b)

  backward : (x : cofib u) → O.second-order .fst .fst (lift-arm x) ≡ outer x
  backward (inl tt) = V.cone-base
  backward (inr d) = V.comparison-ambient d
  backward (push b t) s = second-face b s t

