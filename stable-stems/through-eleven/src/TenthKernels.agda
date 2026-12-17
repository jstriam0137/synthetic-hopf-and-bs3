{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenthKernels where

-- The marked generators of the three James images, their periods,
-- and the finite-family bounds obtained if they have full order.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.ClassicalLow using (first; first-at-one; module H)
open import SuspendedEtaChain using (η₃)
open import StableSecond using (second-stem; second-stem-at-one; eta-square-map)
open import StableStems.Third using (third-stem; third-stem-at-one; generator)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import NextTargets using (eighteen-eight)
open import CyclicKernel using (module Column; product; halve)
open import CyclicTests using (module Test24; covers24)
open import TenthSuspensions

-- Each module exports u, period, and kernel. The last identifies
-- membership in the kernel with being a multiple of u.
module K₈ = Column 23 (third-stem 10) Eight.Current.attaching E₈ kernel-eight
module K₉ = Column 1 (second-stem 13) Nine.Current.attaching E₉ kernel-nine
module K₁₀ = Column 1 (first 16) Ten.Current.attaching E₁₀ kernel-ten

abstract
  mark-eight : K₈.u ≡ ∣ Eight.J.W.w ∘∙ generator 10 ∣₂
  mark-eight = cong (fst Eight.Current.attaching) (third-stem-at-one 10)

  mark-nine : K₉.u ≡ ∣ Nine.J.W.w ∘∙ eta-square-map 13 ∣₂
  mark-nine = cong (fst Nine.Current.attaching) (second-stem-at-one 13)

  mark-ten : K₁₀.u ≡ ∣ Ten.J.W.w ∘∙ H.suspend η₃ 16 ∣₂
  mark-ten = cong (fst Ten.Current.attaching) (first-at-one 16)

-- The last halving is unconditional. All of these statements work
-- with an arbitrary proposed bound k.
abstract
  last : (k : ℕ) → Bound (k · 2) (fst (A 11)) → Bound k (fst (A 12))
  last = halve E₁₁ onto-eleven Eleven.square Eleven.square-suspends-to-zero Eleven.nonzero

  from-ten-bound : ¬ (K₁₀.u ≡ 1π' 20) →
    (k : ℕ) → Bound ((k · 2) · 2) (fst (A 10)) → Bound k (fst (A 12))
  from-ten-bound nz k small = last k
    (halve E₁₀ onto-ten K₁₀.u (K₁₀.killed K₁₀.C.generator) nz (k · 2) small)

  from-nine-bound : ¬ (K₉.u ≡ 1π' 19) → ¬ (K₁₀.u ≡ 1π' 20) →
    (k : ℕ) → Bound (((k · 2) · 2) · 2) (fst (A 9)) → Bound k (fst (A 12))
  from-nine-bound p q k small = from-ten-bound q k
    (halve E₉ onto-nine K₉.u (K₉.killed K₉.C.generator) p ((k · 2) · 2) small)

-- The two tests at eight look at the subgroups of prime order in C₂₄.
module AtEight (p : ¬ (pos 8 ℤ[ A 8 ]· K₈.u ≡ 1π' 18))
               (q : ¬ (pos 12 ℤ[ A 8 ]· K₈.u ≡ 1π' 18)) where
  module Order = Test24.For covers24 K₈.hom p q

  abstract
    cancel : (k : ℕ) → Bound (k · 24) (fst (A 8)) → Bound k (fst (A 9))
    cancel = K₈.divide onto-eight Order.mono

    reduce : Bound 48 (π' 17 (S₊∙ 7)) → Bound 48 (fst (A 9))
    reduce small = cancel 48 (group-equiv-bound eighteen-eight (product (fin-bound 24) small))

    six : Bound 48 (π' 17 (S₊∙ 7)) → ¬ (K₉.u ≡ 1π' 19) → ¬ (K₁₀.u ≡ 1π' 20) →
      Bound 6 (fst (A 12))
    six small a b = from-nine-bound a b 6 (reduce small)
