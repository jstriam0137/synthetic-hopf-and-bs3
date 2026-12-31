{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WordIntervals where

-- Between consecutive word lengths all comparison columns are
-- automatic. At the endpoint of length j+2 use the inverse of j+2.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-assoc; +-comm; +-suc; module PlusBis)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (Inverse)
import WordColumns

module On (g : ℕ) (commute : {X : Type₀} (x y : coHom (4 + g) X) → x ⌣ y ≡ y ⌣ x)
  (p : ℕ) (A : AbGroup ℓ-zero) (h : Killed p (AbGroup→Group A)) where
  module W = WordColumns.At g commute
  module C = W.WithCoefficients p A h
  open W.P using (d; degree)
  open C.R.R.H.C using (All; H)

  private
    abstract
      shift : (j n : ℕ) → suc (d + (j · d + suc n)) ≡ suc (n + suc (degree j))
      shift j n = cong suc (+-assoc d (j · d) (suc n)
        ∙ +-comm (d + j · d) (suc n)
        ∙ cong suc (cong (n +_) (sym (C.idx j))) ∙ sym (+-suc n (degree j)))

      left : (r n : ℕ) → r + suc n ≡ 3 + g → r + (3 + n) ≡ suc d
      left r n e = +-suc r (2 + n) ∙ cong suc (+-suc r (suc n) ∙ cong suc e)

      last : (j : ℕ) → (3 + g) + suc (degree j) ≡ degree (suc j)
      last j = +-suc (3 + g) (degree j) ∙ sym (PlusBis.+'≡+ d (degree j))

  abstract
    first : All (suc (degree 0))
    first = C.R.through

    tail : (j n r : ℕ) → r + n ≡ 3 + g → All (suc (degree j)) → All (n + suc (degree j))
    tail j zero r eq t = t
    tail j (suc n) r eq t = tail j n (suc r) (sym (+-suc r n) ∙ eq) t ,
      subst (λ q → isEquiv (H q)) (shift j n) (C.R.away j n r (left r n eq))

    block : (j : ℕ) → Inverse p (2 + j) → All (suc (degree j)) → All (suc (degree (suc j)))
    block j inv t = subst All (last j) (tail j (3 + g) 0 refl t) , C.column j inv
