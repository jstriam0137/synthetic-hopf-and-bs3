{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.WangBoundedValues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; isProp≤; zero-≤; ≤-refl; ≤-trans; ≤-sucℕ)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangBigradedOperations as Operations
import HopfInvariantOne.Algebra.WangBigradedDifferential as Wang
import HopfInvariantOne.Algebra.WangCobarTargets as Targets
import HopfInvariantOne.Algebra.WangThirdLine as Span

module O = Operations.At

-- Keep the finite induction symbolic. Concrete degree-zero specializations
-- of the normalized cobar groups otherwise expand while checking the recursion.
private
  module Bounded (T Q : ℕ → AbGroup ℓ-zero)
    (named : (k : ℕ) → T k .fst)
    (left : (k : ℕ) → AbGroupHom (T k) (Q k))
    (right : (k : ℕ) → AbGroupHom (T (suc k)) (Q k))
    (nonzero-left : (k : ℕ) → left k .fst (named k) ≡ AbGroupStr.0g (Q k .snd) → Empty.⊥)
    (nonzero-named : (k : ℕ) → named k ≡ AbGroupStr.0g (T k .snd) → Empty.⊥)
    (choices : (k : ℕ) (x : T (suc k) .fst) →
      PT.∥ (x ≡ AbGroupStr.0g (T (suc k) .snd)) ⊎ (x ≡ named (suc k)) ∥₁)
    (last : ℕ) where
    private
      module G (k : ℕ) = AbGroupStr (T k .snd)
      module P (k : ℕ) = AbGroupStr (Q k .snd)
    Values = (k : ℕ) → k ≤ last → T k .fst
    record Data : Type₀ where
      field
        value : Values
        base : value 0 zero-≤ ≡ named 0
        products : (k : ℕ) (h : suc k ≤ last) → P.0g k ≡ P._+_ k
          (left k .fst (value k (≤-trans ≤-sucℕ h))) (right k .fst (value (suc k) h))
    module With (s : Data) where
      open Data s
      private
        forces : (k : ℕ) (h : suc k ≤ last) → value k (≤-trans ≤-sucℕ h) ≡ named k
          → value (suc k) h ≡ G.0g (suc k) → Empty.⊥
        forces k h previous vanishes = nonzero-left k
          (cong (left k .fst) (sym previous) ∙ sym (P.+IdR k _)
           ∙ cong (P._+_ k (left k .fst (value k (≤-trans ≤-sucℕ h))))
             (sym (cong (right k .fst) vanishes ∙ IsGroupHom.pres1 (right k .snd)))
           ∙ sym (products k h))
      abstract
        expected : (k : ℕ) (h : k ≤ last) → value k h ≡ named k
        expected zero h = cong (value 0) (isProp≤ h zero-≤) ∙ base
        expected (suc k) h = PT.rec (G.is-set (suc k) _ _)
          (λ { (inl eq) → Empty.rec (forces k h (expected k (≤-trans ≤-sucℕ h)) eq)
             ; (inr e) → e }) (choices k (value (suc k) h))
        nonzero : value last ≤-refl ≡ G.0g last → Empty.⊥
        nonzero h = nonzero-named last (sym (expected last ≤-refl) ∙ h)

module At (last : ℕ) where
  private
    quartic : (k : ℕ) → O.left k .fst (O.expected k) ≡ Wang.Q.0g k → Empty.⊥
    quartic k h = Targets.At.quartic-nonzero k (sym (O.left-computes k) ∙ h)
  open Bounded O.Target O.PairTarget O.expected O.left O.right quartic Targets.At.target-nonzero
    Span.At.third-line last public using (Values; Data; module With)
