{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.ConjugatedSphereArrow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.Pushout.Base using (cofib∙)
import HopfInvariantOne.Geometry.CofiberEquivalence as Cof
import HopfInvariantOne.Geometry.SuspendedSqWitness as W

module At {A B X Y : Pointed₀} (a : A ≃∙ X) (b : B ≃∙ Y) (f : A →∙ B) where
  forward = ≃∙map b ∘∙ (f ∘∙ ≃∙map (invEquiv∙ a))
  private
    sq : (x : typ A) → b .fst .fst (f .fst x) ≡ forward .fst (a .fst .fst x)
    sq x = cong (λ u → b .fst .fst (f .fst u)) (sym (retEq (a .fst) x))
    module C = Cof.Construction (f .fst) (forward .fst) (a .fst) (b .fst) sq using (cofiberEquiv)
  abstract
    detection : (n i : ℕ) (p : i ≤ n) → W.Witness (cofib∙ (f .fst)) n i p → W.Witness (cofib∙ (forward .fst)) n i p
    detection n i p = W.pull (invEquiv∙ C.cofiberEquiv) n i p

module Twice {A B C X Y Z : Pointed₀} (a : A ≃∙ X) (b : B ≃∙ Y) (c : C ≃∙ Z)
  (f : A →∙ B) (g : B →∙ C) where
  private
    h = ≃∙map c
    b₊ = ≃∙map b
    b₋ = ≃∙map (invEquiv∙ b)
    a₋ = ≃∙map (invEquiv∙ a)
    v = f ∘∙ a₋
    cancels : b₋ ∘∙ (b₊ ∘∙ v) ≡ v
    cancels = sym (∘∙-assoc b₋ b₊ v) ∙ cong (_∘∙ v) (≃∙→ret/sec∙ b .fst) ∙ ∘∙-idʳ v
  compose : At.forward b c g ∘∙ At.forward a b f ≡ h ∘∙ ((g ∘∙ f) ∘∙ a₋)
  compose = ∘∙-assoc h (g ∘∙ b₋) (b₊ ∘∙ v)
    ∙ cong (h ∘∙_) (∘∙-assoc g b₋ (b₊ ∘∙ v) ∙ cong (g ∘∙_) cancels ∙ sym (∘∙-assoc g f a₋))
