{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.FiniteParityUniqueness where

-- A linear Boolean functional on a finite function space is uniquely
-- specified by its action on functions supported at a single input.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool; false; _⊕_)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
import Cubical.Data.Empty as E
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coords
import HopfInvariantOne.Algebra.FiniteBlockParity as Parity

module At {A : Type₀} (order : isFinOrd A) (f : (A → Bool) → Bool)
  (add : ∀ u v → f (λ i → u i ⊕ v i) ≡ f u ⊕ f v)
  (single : (a : A) (u : A → Bool) → (∀ b → (b ≡ a → E.⊥) → u b ≡ false) → f u ≡ u a) where
  private
    finite = isFinOrd→isFinSet order
    module C = Coords.Canonical A (isFinSet→Discrete finite) Scalars using
      (module S; Coordinates; forward; equivalence; basis-off-diagonal)
    module P = Parity.At order using (single; parity; parity-add)
    left right : AbGroupHom C.Coordinates Scalars
    left = f , makeIsGroupHom add
    right = P.parity , makeIsGroupHom P.parity-add
    agrees : ∀ x → f (C.forward .fst x) ≡ P.parity (C.forward .fst x)
    agrees = C.S.hom-agreement Scalars (compGroupHom C.forward left) (compGroupHom C.forward right)
      λ a b → let v = C.forward .fst (C.S.basis a .fst b)
                  off = λ j ne → C.basis-off-diagonal a j (λ e → ne (sym e)) b
              in single a v off ∙ sym (P.single a v off)
  unique : ∀ u → f u ≡ P.parity u
  unique u = cong f (sym at-u) ∙ agrees (invEq e u) ∙ cong P.parity at-u
    where
    e = C.equivalence finite .fst
    at-u = secEq e u
