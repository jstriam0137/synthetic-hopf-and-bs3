{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DiagonalRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙; left-inclusion; right-inclusion; module Binary)
open import AdamsTerms using (H)
open IsGroupHom

-- In the range of the wedge-to-product comparison, the diagonal
-- evaluates any two-variable class as the sum of its restrictions.
module At (X : Pointed₀) (n : ℕ) (c : isConnected (2 + n) (typ X))
  (r : ℕ) (h : 2 + r ≤ suc n + suc n) where
  P = Product∙ X X
  i = left-inclusion X X
  k = right-inclusion X X
  p : P →∙ X
  p = fst , refl
  q : P →∙ X
  q = snd , refl

  δ : X →∙ P
  δ = (λ x → x , x) , refl
  module A = AbGroupStr (snd (H X r))
  private
    module C = AbGroupStr (snd (H P r))
    module E = Functor ℤ/2 r using (compose; constant; homotopy; identity)
    e = fst (Binary.equivalence ℤ/2 r X X n n c c h)
    read = coHomFun∙ {A = X} {B = P} {G = ℤ/2} r

  module With (a : fst (H P r)) where
    u = coHomFun∙ r p (read i a)
    v = coHomFun∙ r q (read k a)
    private
      abstract
        first : read i a ≡ read i (u C.+ v)
        first = sym (E.compose i p (read i a) ∙ E.homotopy (p ∘∙ i) (idfun∙ X) (λ _ → refl) (read i a)
            ∙ E.identity X (read i a)) ∙ sym (A.+IdR _)
          ∙ cong (read i u A.+_) (sym (E.compose i q (read k a) ∙ E.homotopy (q ∘∙ i) (const∙ _ _)
            (λ _ → refl) (read k a) ∙ E.constant X X (read k a)))
          ∙ sym (pres· (snd (coHomHom∙ {G = ℤ/2} r i)) u v)

        last : read k a ≡ read k (u C.+ v)
        last = sym (E.compose k q (read k a) ∙ E.homotopy (q ∘∙ k) (idfun∙ X) (λ _ → refl) (read k a)
            ∙ E.identity X (read k a)) ∙ sym (A.+IdL _)
          ∙ cong (A._+ read k v) (sym (E.compose k p (read i a) ∙ E.homotopy (p ∘∙ k) (const∙ _ _)
            (λ _ → refl) (read i a) ∙ E.constant X X (read i a)))
          ∙ sym (pres· (snd (coHomHom∙ {G = ℤ/2} r k)) u v)

        compare : a ≡ u C.+ v
        compare = sym (retEq e a) ∙ cong (invEq e) (λ t → first t , last t) ∙ retEq e (u C.+ v)

    abstract
      formula : read δ a ≡ read i a A.+ read k a
      formula = cong (read δ) compare ∙ pres· (snd (coHomHom∙ {G = ℤ/2} r δ)) u v
        ∙ cong₂ A._+_ (E.compose δ p (read i a)
            ∙ E.homotopy (p ∘∙ δ) (idfun∙ X) (λ _ → refl) (read i a) ∙ E.identity X (read i a))
          (E.compose δ q (read k a)
            ∙ E.homotopy (q ∘∙ δ) (idfun∙ X) (λ _ → refl) (read k a) ∙ E.identity X (read k a))
