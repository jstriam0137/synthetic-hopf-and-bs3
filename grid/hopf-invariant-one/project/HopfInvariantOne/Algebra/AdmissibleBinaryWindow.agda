{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AdmissibleBinaryWindow where

-- Binary expansion on *actual monomials* of the polynomial algebra on
-- strict words. In fixed degree D the selected positions in the finite
-- masks are the distinct factors (I,r); the map takes their product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as F
import Cubical.HITs.FreeComMonoids.Base as FCM
open import HopfInvariantOne.Algebra.AdmissibleWords using (Strict; degree; Limited)
import HopfInvariantOne.Algebra.AdmissibleCutoff as Cut
open import HopfInvariantOne.Algebra.AdmissiblePolynomialWindow using (discrete-strict)
import HopfInvariantOne.Algebra.MonomialMultiplicity as Counts
import HopfInvariantOne.Algebra.MayMonomialWeight as Mult
import HopfInvariantOne.Algebra.PolynomialCoefficients as Degree
import HopfInvariantOne.Algebra.BinarySubset as Bits
open import HopfInvariantOne.Algebra.MayBinaryRectangleDegree using (degree-below-power)
open import HopfInvariantOne.Algebra.MayTensorWeight using (sumFin; sumFin-single; sumFin-zero; sumFin-cong)

import HopfInvariantOne.Algebra.AdmissibleBinaryMonomials as B

module At (n D : ℕ) (positive : 0 < n) where
  open B.At n D positive
  bounded-reconstruct : ∀ m → deg m ≤ D → encode (decode m) ≡ m
  bounded-reconstruct m degree-D = E.multiplicity-extensional _ _ (λ v → cases v (splitℕ-< D (C.cost v)))
    where
    cases : ∀ v → (D < C.cost v) ⊎ (C.cost v ≤ D) → M.multiplicity v (encode (decode m)) ≡ M.multiplicity v m
    cases v (inr bound) = subst (λ w → M.multiplicity w (encode (decode m)) ≡ M.multiplicity w m)
      (cong fst (secEq C.indices (v , bound)))
      (count (decode m) i ∙ Bits.value-bitsOf D (M.multiplicity (C.label i) m)
        (≤<-trans (≤-trans (count-bound (C.label i) m) degree-D) (degree-below-power D)))
      where i = invEq C.indices (v , bound)
    cases v (inl high) = count-other (decode m) v
      (λ i p → <-irrefl (<≤-trans high (subst (_≤ D) (cong C.cost (sym p)) (C.indices .fst i .snd))))
      ∙ sym (too-large v m (≤<-trans degree-D high))


  module In (q : ℕ) (bound : q ≤ D) where
    Slices = Σ[ r ∈ Rows ] weight r ≡ q
    Mons = Σ[ m ∈ M.Monomial ] deg m ≡ q
    encode-slice : Slices → Mons
    encode-slice (rows , p) = encode rows , weight-compute rows ∙ p
    decode-slice : Mons → Slices
    decode-slice (m , e) = decode m , sym (weight-compute (decode m))
      ∙ cong deg (bounded-reconstruct m (subst (_≤ D) (sym e) bound)) ∙ e
    equivalence : Slices ≃ Mons
    equivalence = isoToEquiv (iso encode-slice decode-slice
      (λ m → Σ≡Prop (λ _ → isSetℕ _ _) (bounded-reconstruct (m .fst) (subst (_≤ D) (sym (m .snd)) bound)))
      (λ rows → Σ≡Prop (λ _ → isSetℕ _ _) (decode-encode (rows .fst))))
