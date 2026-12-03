{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedCofiberArmMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Geometry.IteratedCofiberInterchange as Change

module At {ℓ : Level} {A B C D : Type ℓ}
  (f : A → B) (g : A → C) (u : B → D) (v : C → D)
  (square : (a : A) → u (f a) ≡ v (g a)) where
  module O = Change.Construction f g u v square using (module First; module Second; module FirstBoundary; module SecondBoundary; first-order; second-order; interchange; common-comparison)
  module H = O.FirstBoundary using (comparison; cone-base; comparison-ambient; module LeftCone)
  module V = O.SecondBoundary using (comparison; cone-base; comparison-ambient; module RightCone)
  Horizontal = cofib O.First.relative
  Vertical = cofib O.Second.relative
  Total = cofib O.First.attachment

  lift-arm : cofib u → Total
  lift-arm (inl tt) = inl tt
  lift-arm (inr d) = inr d
  lift-arm (push b t) = push (inl b) t

  quotient : cofib u → Horizontal
  quotient = inr
  outer : cofib u → Vertical
  outer (inl tt) = inl tt
  outer (inr d) = inr (inr d)
  outer (push b t) = push (inr b) t

