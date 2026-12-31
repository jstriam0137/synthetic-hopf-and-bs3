{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableIterate where

-- Freudenthal for the actual iterated suspension, including the
-- cases where the source is several steps inside the stable range.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; idEquiv; compEquiv; invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _∸_; +∸; +-suc)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective; isSurjective)
open import StableStems.Range using (suspension-step)
open import SuspensionComposition using (iterate)

module At (n d q : ℕ) (range : d + suc d ≡ (q + 2) + n) where
  private
    abstract
      grows : (k : ℕ) → (k + d) + suc (k + d) ≡ ((k + q) + 2) + (k + n)
      grows zero = range
      grows (suc k) = cong suc (+-suc (k + d) (suc (k + d))
        ∙ cong suc (grows k) ∙ sym (+-suc ((k + q) + 2) (k + n)))

  abstract
    stable : (k : ℕ) → isEquiv (fst (iterate n d k))
    stable zero = snd (idEquiv _)
    stable (suc k) = snd (compEquiv (fst (iterate n d k) , stable k) (fst (suspension-step (k + n) (k + d) (k + q)
      (cong (_∸ (k + n)) (grows k) ∙ +∸ ((k + q) + 2) (k + n)))))

    onto : (k : ℕ) → isSurjective (iterate n d k)
    onto k x = let e = fst (iterate n d k) , stable k in T.∣ invEq e x , secEq e x ∣₁

    mono : (k : ℕ) → isInjective (iterate n d k)
    mono k x p = let f = iterate n d k ; e = fst f , stable k in
      sym (retEq e x) ∙ cong (invEq e) (p ∙ sym (IsGroupHom.pres1 (snd f))) ∙ retEq e _
