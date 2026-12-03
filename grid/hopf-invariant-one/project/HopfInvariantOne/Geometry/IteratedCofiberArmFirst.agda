{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCofiberArmFirst where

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
  open Arms.At f g u v square using (module H; module O; lift-arm; quotient; Horizontal)

  private
    middle : cofib u → Horizontal
    middle (inl tt) = inl tt
    middle (inr d) = inr (inr d)
    middle (push b t) = H.LeftCone.normal b t

    across : (x : cofib u) → H.comparison .fst (lift-arm x) ≡ middle x
    across (inl tt) = H.cone-base
    across (inr d) = H.comparison-ambient d
    across (push b t) s = H.LeftCone.face b s t

    replace-apex : (x : cofib u) → middle x ≡ quotient x
    replace-apex (inl tt) = push (inl tt)
    replace-apex (inr d) = refl
    replace-apex (push b t) s = compPath-filler' (push (inl tt)) (cong quotient (push b)) (~ s) t

  forward : (x : cofib u) → O.first-order .fst .fst (lift-arm x) ≡ quotient x
  forward x = across x ∙ replace-apex x

