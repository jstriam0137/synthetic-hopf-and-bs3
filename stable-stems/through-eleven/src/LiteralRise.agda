{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LiteralRise where

-- Compare iterated ordinary suspensions with the homomorphisms on π'.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupHom)
open import SuspendedClasses using (S; normalize)

module From (n : ℕ) (X : Pointed₀) where
  rise : (k : ℕ) → GroupHom (π'Gr n X) (π'Gr (k + n) (S k X))
  rise zero = idGroupHom
  rise (suc k) = compGroupHom (rise k) (suspMapπ'Hom (k + n))

  literal : (k : ℕ) → (S₊∙ (suc n) →∙ X) → (S₊∙ (suc (k + n)) →∙ S k X)
  literal zero f = f
  literal (suc k) f = suspFun∙ (fst (literal k f))

  abstract
    compare : (k : ℕ) (f : S₊∙ (suc n) →∙ X) → ∣ literal k f ∣₂ ≡ fst (rise k) ∣ f ∣₂
    compare zero f = refl
    compare (suc k) f = cong ∣_∣₂ (normalize (k + n) (literal k f))
      ∙ cong (fst (suspMapπ'Hom (k + n))) (compare k f)
