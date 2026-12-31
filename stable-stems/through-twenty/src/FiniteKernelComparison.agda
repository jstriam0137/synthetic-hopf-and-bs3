{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiniteKernelComparison where

-- Compare two images by testing their difference against a finite
-- list of kernel elements. No decision procedure on the codomain
-- and no choice of representatives of a quotient are needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (Fin; any?)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open IsGroupHom

module Along {K G X : Group₀} (i : GroupHom K G) (q : GroupHom G X)
  (kill : (x : fst K) → isInKer q (fst i x))
  (exact : (x : fst G) → isInKer q x → isInIm i x)
  (m : ℕ) (small : Fin m ≃ fst K) (test : Discrete (fst G)) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd X)
    kernel : (x : fst G) → Dec (isInKer q x)
    kernel x with any? {n = m} {P = λ j → fst i (fst small j) ≡ x} (λ j → test (fst i (fst small j)) x)
    ... | yes (j , p) = yes (cong (fst q) (sym p) ∙ kill (fst small j))
    ... | no h = no (λ z → T.rec Empty.isProp⊥ (λ { (v , t) →
      h (invEq small v , cong (fst i) (secEq small v) ∙ t) }) (exact x z))

  abstract
    compare : (x y : fst G) → Dec (fst q x ≡ fst q y)
    compare x y with kernel (x A.· A.inv y)
    ... | yes z = yes (GroupTheory.·CancelR X (B.inv (fst q y))
      (cong (fst q x B.·_) (sym (presinv (snd q) y)) ∙ sym (pres· (snd q) _ _) ∙ z
        ∙ sym (B.·InvR (fst q y))))
    ... | no h = no (λ p → h (pres· (snd q) x _ ∙ cong₂ B._·_ p (presinv (snd q) y) ∙ B.·InvR _))
