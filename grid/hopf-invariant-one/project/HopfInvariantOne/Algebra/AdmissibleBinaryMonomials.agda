{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AdmissibleBinaryMonomials where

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

module At (n D : ℕ) (positive : 0 < n) where
  V = Strict n
  module C = Cut.At n D using (cost; size; indices; label; injective)
  module M = Mult.Construction V (discrete-strict n) (λ _ → 0) using
    (Monomial; multiplicity; indicator; indicator-self; indicator-other; power; generator-power-self; generator-power-other)
  module E = Counts.Construction V (discrete-strict n) using (multiplicity-extensional)
  deg = Degree.Degree.value V C.cost
  Rows = F.Fin C.size → Bits.Mask D
  Monomials = Σ[ m ∈ M.Monomial ] deg m ≡ D
  product : ∀ k → (F.Fin k → M.Monomial) → M.Monomial
  product zero f = FCM.ε
  product (suc k) f = f F.zero FCM.· product k (λ i → f (F.suc i))
  extent : ∀ (h : M.Monomial → ℕ) → h FCM.ε ≡ 0 → (∀ x y → h (x FCM.· y) ≡ h x + h y)
    → ∀ k f → h (product k f) ≡ sumFin k (λ i → h (f i))
  extent h unit join zero f = unit
  extent h unit join (suc k) f = join (f F.zero) (product k (λ i → f (F.suc i)))
    ∙ cong (h (f F.zero) +_) (extent h unit join k (λ i → f (F.suc i)))
  term : Rows → F.Fin C.size → M.Monomial
  term rows i = M.power FCM.⟦ C.label i ⟧ (Bits.bitValue (rows i))
  encode : Rows → M.Monomial
  encode rows = product C.size (term rows)
  decode : M.Monomial → Rows
  decode m i = Bits.bitsOf D (M.multiplicity (C.label i) m)
  count : ∀ rows i → M.multiplicity (C.label i) (encode rows) ≡ Bits.bitValue (rows i)
  count rows i = extent (M.multiplicity (C.label i)) refl (λ _ _ → refl) C.size (term rows)
    ∙ sumFin-single C.size i _ (λ j → M.multiplicity (C.label i) (term rows j))
       (M.generator-power-self (C.label i) (Bits.bitValue (rows i)))
       (λ j ne → M.generator-power-other (C.label i) (C.label j)
         (λ same → ne (sym (C.injective i j same))) (Bits.bitValue (rows j)))
  count-other : ∀ rows v → (∀ i → ¬ (v ≡ C.label i)) → M.multiplicity v (encode rows) ≡ 0
  count-other rows v ne = extent (M.multiplicity v) refl (λ _ _ → refl) C.size (term rows)
    ∙ sumFin-zero C.size _ (λ i → M.generator-power-other v (C.label i) (ne i) (Bits.bitValue (rows i)))
  decode-encode : ∀ rows → decode (encode rows) ≡ rows
  decode-encode rows = funExt λ i → cong (Bits.bitsOf D) (count rows i) ∙ Bits.bitsOf-value D (rows i)

  indicator≤one : ∀ v w → M.indicator v w ≤ 1
  indicator≤one v w = cases (discrete-strict n v w)
    where
    cases : Dec (v ≡ w) → M.indicator v w ≤ 1
    cases (yes p) = ≤-reflexive (cong (M.indicator v) (sym p) ∙ M.indicator-self v)
    cases (no ne) = subst (_≤ 1) (sym (M.indicator-other v w ne)) zero-≤
  count-bound : ∀ v m → M.multiplicity v m ≤ deg m
  count-bound v = FCM.ElimProp.f {B = λ m → M.multiplicity v m ≤ deg m} isProp≤
    (λ w → ≤-trans (indicator≤one v w) (≤-trans positive ≤SumLeft)) ≤-refl (λ l r → ≤-+-≤ l r)
  too-large : ∀ v m → deg m < C.cost v → M.multiplicity v m ≡ 0
  too-large v = FCM.ElimProp.f {B = λ m → deg m < C.cost v → M.multiplicity v m ≡ 0}
    (isPropΠ (λ _ → isSetℕ _ _))
    (λ w small → M.indicator-other v w (λ p → <-irrefl (subst (_< C.cost v) (cong C.cost (sym p)) small)))
    (λ _ → refl)
    (λ ih jh small → cong₂ _+_ (ih (≤<-trans ≤SumLeft small)) (jh (≤<-trans ≤SumRight small)))
  reconstruct : ∀ m → deg m ≡ D → encode (decode m) ≡ m
  reconstruct m degree-D = E.multiplicity-extensional _ _ (λ v → cases v (splitℕ-< D (C.cost v)))
    where
    cases : ∀ v → (D < C.cost v) ⊎ (C.cost v ≤ D) → M.multiplicity v (encode (decode m)) ≡ M.multiplicity v m
    cases v (inr bound) = subst (λ w → M.multiplicity w (encode (decode m)) ≡ M.multiplicity w m)
      (cong fst (secEq C.indices (v , bound)))
      (count (decode m) i ∙ Bits.value-bitsOf D (M.multiplicity (C.label i) m)
        (≤<-trans (subst (M.multiplicity (C.label i) m ≤_) degree-D (count-bound (C.label i) m)) (degree-below-power D)))
      where i = invEq C.indices (v , bound)
    cases v (inl high) = count-other (decode m) v
      (λ i p → <-irrefl (<≤-trans high (subst (_≤ D) (cong C.cost (sym p)) (C.indices .fst i .snd))))
      ∙ sym (too-large v m (subst (_< C.cost v) (sym degree-D) high))

  power-degree : ∀ v a → deg (M.power FCM.⟦ v ⟧ a) ≡ a · C.cost v
  power-degree v zero = refl
  power-degree v (suc a) = cong (C.cost v +_) (power-degree v a)
  weight : Rows → ℕ
  weight rows = sumFin C.size (λ i → Bits.sumPowers (rows i) · C.cost (C.label i))
  weight-compute : ∀ rows → deg (encode rows) ≡ weight rows
  weight-compute rows = extent deg refl (λ _ _ → refl) C.size (term rows)
    ∙ sumFin-cong C.size _ _ (λ i → power-degree (C.label i) (Bits.bitValue (rows i))
      ∙ cong (_· C.cost (C.label i)) (sym (Bits.sumPowers-value (rows i))))
  Squarefree = Σ[ r ∈ Rows ] weight r ≡ D
  to-monomial : Squarefree → Monomials
  to-monomial (r , p) = encode r , weight-compute r ∙ p
  to-subset : Monomials → Squarefree
  to-subset (m , p) = decode m , sym (weight-compute (decode m)) ∙ cong deg (reconstruct m p) ∙ p
  binary-index : Squarefree ≃ Monomials
  binary-index = isoToEquiv (iso to-monomial to-subset
    (λ m → Σ≡Prop (λ _ → isSetℕ _ _) (reconstruct (m .fst) (m .snd)))
    (λ r → Σ≡Prop (λ _ → isSetℕ _ _) (decode-encode (r .fst))))
