{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphericalBinaryHit where

-- One nonzero spherical evaluation realizes all mod-two coefficients.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'∘∙Hom)
import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity

module At (k : ℕ) where
  private
    module S = Parity.Sphere k using (E; coefficient)
    n = suc (suc k)
    e = fst S.coefficient
    zero : π' n S.E
    zero = 1π' n

    reflect : (a b : π' n S.E) → fst e a ≡ fst e b → a ≡ b
    reflect a b p = sym (retEq e a) ∙ cong (invEq e) p ∙ retEq e b

    bit : (i : Fin 2) → (i ≡ fzero) ⊎ (i ≡ fone)
    bit = ℤ/2-elim (inl refl) (inr refl)

    decode : (a : π' n S.E) → fst e a ≡ fzero → a ≡ zero
    decode a p = reflect a zero (p ∙ sym (IsGroupHom.pres1 (snd S.coefficient)))

  cases : (a : π' n S.E) → ¬ (a ≡ zero) → (b : π' n S.E) → (b ≡ zero) ⊎ (b ≡ a)
  cases a live b = decide (bit (fst e b)) (bit (fst e a))
    where
    decide : (fst e b ≡ fzero) ⊎ (fst e b ≡ fone) →
             (fst e a ≡ fzero) ⊎ (fst e a ≡ fone) → (b ≡ zero) ⊎ (b ≡ a)
    decide (inl p) _ = inl (decode b p)
    decide (inr _) (inl q) = Empty.rec (live (decode a q))
    decide (inr p) (inr q) = inr (reflect b a (p ∙ sym q))

  module On {X : Pointed₀} (f : X →∙ S.E) where
    p = π'∘∙Hom (suc k) f
    onto : (u : π' n X) → ¬ (fst p u ≡ zero) → isSurjective p
    onto u live y = choose (cases (fst p u) live y)
      where
      choose : (y ≡ zero) ⊎ (y ≡ fst p u) → _
      choose (inl z) = T.∣ 1π' n , IsGroupHom.pres1 (snd p) ∙ sym z ∣₁
      choose (inr h) = T.∣ u , sym h ∣₁
