{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryAxisCorrection where

-- Project onto the kernel of an F₂-valued character along a
-- distinguished direction. This also keeps track of other tests.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import BinaryFrames using (Two)
import ProbeDecoder
open IsGroupHom

module Along (V : AbGroup ℓ-zero) (two : Two V) (a : fst V)
  (ψ : AbGroupHom V Scalars) (live : fst ψ a ≡ true) where
  private
    module A = AbGroupStr (snd V)
    module B = AbGroupStr (snd Scalars)
    module L = ProbeDecoder.At V two using (line; scale)

  project : AbGroupHom V V
  project = addGroupHom V V idGroupHom (compGroupHom ψ (L.line a))
  move = fst project

  abstract
    preserves : {U : AbGroup ℓ-zero} (f : AbGroupHom V U) →
      fst f a ≡ AbGroupStr.0g (snd U) → (x : fst V) → fst f (move x) ≡ fst f x
    preserves {U} f h x = pres· (snd f) x _ ∙ cong (fst f x C.+_) (go (fst ψ x)) ∙ C.+IdR _
      where
      module C = AbGroupStr (snd U)
      go : (b : Bool) → fst f (L.scale a b) ≡ C.0g
      go false = pres1 (snd f)
      go true = h

    clears : (φ : AbGroupHom V Scalars) → fst φ a ≡ true →
      (x : fst V) → fst φ x ≡ fst ψ x → fst φ (move x) ≡ false
    clears φ h x e = pres· (snd φ) x _ ∙ cong₂ B._+_ e (go (fst ψ x)) ∙ twice (fst ψ x)
      where
      go : (b : Bool) → fst φ (L.scale a b) ≡ b
      go false = pres1 (snd φ)
      go true = h
      twice : (b : Bool) → b B.+ b ≡ false
      twice false = refl
      twice true = refl

    cleared : (x : fst V) → fst ψ (move x) ≡ false
    cleared x = clears ψ live x refl

    fixes : (x : fst V) → fst ψ x ≡ false → move x ≡ x
    fixes x e = cong (λ b → x A.+ L.scale a b) e ∙ A.+IdR _

    idempotent : (x : fst V) → move (move x) ≡ move x
    idempotent x = fixes (move x) (cleared x)
