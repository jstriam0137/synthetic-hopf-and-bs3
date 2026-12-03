{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangBigradedDifferential where

-- Conditional induction in the actual normalized cobar groups. All
-- polynomial relations and nonvanishing statements used here are
-- established in those groups. Its remaining inputs are stated below.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.WangBigradedOperations as Operations
import HopfInvariantOne.Algebra.MilnorAdjacentProducts as Products
import HopfInvariantOne.Algebra.WangCobarTargets as Targets

module O = Operations.At
module T (r : ℕ) = AbGroupStr (O.Target r .snd)
module Q (r : ℕ) = AbGroupStr (O.PairTarget r .snd)

module WithDifferentials
  (first : (r : ℕ) → AbGroupHom (O.Source r) (O.Target r))
  (second : (r : ℕ) → AbGroupHom (O.PairSource r) (O.PairTarget r))
  (leibniz : (r : ℕ) → second r .fst (O.adjacent r) ≡ Q._+_ r
    (O.left r .fst (first r .fst (O.h r))) (O.right r .fst (first (suc r) .fst (O.h (suc r)))))
  where
  value : (r : ℕ) → O.Target r .fst
  value r = first r .fst (O.h r)

  next-nonzero : (r : ℕ) → value r ≡ O.expected r → value (suc r) ≡ T.0g (suc r) → ⊥
  next-nonzero r previous vanishes = Targets.At.quartic-nonzero r
    (sym (O.left-computes r) ∙ cong (O.left r .fst) (sym previous) ∙ sym (Q.+IdR r _)
      ∙ cong (Q._+_ r (O.left r .fst (value r)))
          (sym (cong (O.right r .fst) vanishes ∙ IsGroupHom.pres1 (O.right r .snd)))
      ∙ sym (leibniz r) ∙ cong (second r .fst) (Products.At.ascending (O.j r))
      ∙ IsGroupHom.pres1 (second r .snd))

  module WithLine
    (base : value 0 ≡ O.expected 0)
    (alternatives : (r : ℕ) → PT.∥ (value (suc r) ≡ T.0g (suc r)) ⊎
      (value (suc r) ≡ O.expected (suc r)) ∥₁) where

    differential : (r : ℕ) → value r ≡ O.expected r
    differential zero = base
    differential (suc r) = PT.rec (T.is-set (suc r) _ _)
      (λ { (inl z) → Empty.rec (next-nonzero r (differential r) z) ; (inr e) → e })
      (alternatives r)

    nonzero : (r : ℕ) → value r ≡ T.0g r → ⊥
    nonzero r equal = Targets.At.target-nonzero r (sym (differential r) ∙ equal)
