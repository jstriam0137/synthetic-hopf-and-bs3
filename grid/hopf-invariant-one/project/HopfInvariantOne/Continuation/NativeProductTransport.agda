{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.NativeProductTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fiber

module Lower {A B C D Z K : Pointed₀} (f : A →∙ B) (g : C →∙ D)
  (a : A →∙ C) (b : B →∙ D) (square : b ∘∙ f ≡ g ∘∙ a)
  (u : Z →∙ fiber∙ f) (mid : K →∙ A) (v : Z →∙ K)
  (projects : Fiber.projection f ∘∙ u ≡ mid ∘∙ v) where
  private module S = Fiber.Square f g a b square using (on-fiber; projection-square)
  map : Z →∙ fiber∙ g
  map = S.on-fiber ∘∙ u
  abstract
    triangle : Fiber.projection g ∘∙ map ≡ (a ∘∙ mid) ∘∙ v
    triangle = sym (∘∙-assoc (Fiber.projection g) S.on-fiber u)
      ∙ cong (_∘∙ u) S.projection-square ∙ ∘∙-assoc a (Fiber.projection f) u
      ∙ cong (a ∘∙_) projects ∙ sym (∘∙-assoc a mid v)

abstract
  upper : {A B C D Z K : Pointed₀} (f : A →∙ B) (g : C →∙ D)
    (a : A →∙ C) (b : B →∙ D) (square : b ∘∙ f ≡ g ∘∙ a)
    (k : Z →∙ K) (m : K →∙ B) (t : Z →∙ A) (c : m ∘∙ k ≡ f ∘∙ t)
    → (b ∘∙ m) ∘∙ k ≡ g ∘∙ (a ∘∙ t)
  upper f g a b square k m t c = ∘∙-assoc b m k ∙ cong (b ∘∙_) c
    ∙ sym (∘∙-assoc b f t) ∙ cong (_∘∙ t) square ∙ ∘∙-assoc g a t
