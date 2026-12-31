{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryCohomologyCorrection where

-- The correction along a specified cohomology class acts on
-- actual pointed representatives when the direction does.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import TwentyRelativeDomain using (add)
import ProbeDecoder
import BinaryAxisCorrection

choose : {W : Pointed₀} (n : ℕ) → Bool → (W →∙ K n) → W →∙ K n
choose n false a = const∙ _ _
choose n true a = a

module On (W : Pointed₀) (n : ℕ) (a : W →∙ K n)
  (ψ : AbGroupHom (H W n) Scalars) (live : fst ψ ∣ a ∣₂ ≡ true) where
  private module L = ProbeDecoder.At (H W n) (At.red-two W n) using (module A; scale)
  open BinaryAxisCorrection.Along (H W n) (At.red-two W n) ∣ a ∣₂ ψ live public

  shift : Bool → W →∙ K n
  shift b = choose n b a

  correct : (W →∙ K n) → W →∙ K n
  correct f = add n f (shift (fst ψ ∣ f ∣₂))

  abstract
    reads : (f : W →∙ K n) → ∣ correct f ∣₂ ≡ move ∣ f ∣₂
    reads f = go (fst ψ ∣ f ∣₂)
      where
      go : (b : Bool) → ∣ add n f (shift b) ∣₂ ≡ L.A._+_ ∣ f ∣₂ (L.scale ∣ a ∣₂ b)
      go false = refl
      go true = refl
