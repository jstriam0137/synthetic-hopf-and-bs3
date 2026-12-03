{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCofiberOneArm where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.IteratedCofiberArmMaps as Arms

import HopfInvariantOne.Geometry.IteratedCofiberArmFirst as First
import HopfInvariantOne.Geometry.IteratedCofiberArmSecond as Second

module At {ℓ : Level} {A B C D : Type ℓ}
  (f : A → B) (g : A → C) (u : B → D) (v : C → D)
  (square : (a : A) → u (f a) ≡ v (g a)) where
  open Arms.At f g u v square public using (module O; quotient; outer; lift-arm)
  open First.At f g u v square using (forward)
  open Second.At f g u v square using (backward)

  interchange : (x : cofib u) → O.interchange .fst .fst (quotient x) ≡ outer x
  interchange x = cong (O.interchange .fst .fst) (sym (forward x))
    ∙ (λ t → O.common-comparison t .fst (lift-arm x)) ∙ backward x
