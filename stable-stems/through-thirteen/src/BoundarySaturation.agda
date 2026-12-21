{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BoundarySaturation where

-- A boundary map out of a group of size at most n is injective
-- as soon as its image contains an n-element family. The family
-- can live in another group mapping monomorphically to the target.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; retEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isMono; isInjective)
open import StemThree.FiniteFamilyBound using (Bound; finite-choice)
open import StemThree.BoundExhaustion using (exhausts)
open IsGroupHom

module At {n : ℕ} {U V W : Group₀} (small : Bound n (fst V)) (e : Fin n ≃ fst U)
  (i : GroupHom U W) (mono : isMono i) (δ : GroupHom V W)
  (hit : (u : fst U) → isInIm δ (fst i u)) where
  private
    module A = GroupStr (snd V)
    a : Fin n → fst W
    a k = fst i (fst e k)
    Lifted = (k : Fin n) → Σ[ v ∈ fst V ] fst δ v ≡ a k

    module With (s : Lifted) where
      b : Fin n → fst V
      b k = fst (s k)
      detects : {k l : Fin n} → fst δ (b k) ≡ fst δ (b l) → k ≡ l
      detects {k} {l} p = sym (retEq e k)
        ∙ cong (Cubical.Foundations.Equiv.invEq e)
          (mono {fst e k} {fst e l} (sym (snd (s k)) ∙ p ∙ snd (s l))) ∙ retEq e l
      onto = exhausts small b (λ {k} {l} p → detects {k} {l} (cong (fst δ) p))
      abstract
        faithful : isInjective δ
        faithful v p = T.rec2 (A.is-set _ _) (λ { (k , q) (l , r) → sym q
          ∙ cong b (detects {k} {l} (cong (fst δ) q ∙ p ∙ sym (pres1 (snd δ)) ∙ cong (fst δ) (sym r))) ∙ r })
          (onto v) (onto A.1g)

  abstract
    injective : isInjective δ
    injective v p = T.rec (A.is-set _ _) (λ s → With.faithful s v p)
      (finite-choice (λ k → hit (fst e k)))
