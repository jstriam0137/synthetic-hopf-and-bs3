{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayNormalizedGraded where

-- The actual associated graded of the normalized May filtered
-- complex, and its genuine kernel/image cohomology in every positive
-- cohomological degree. No identification with a polynomial page or
-- the synthetic Steenrod Ext is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (≤-sucℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Unit using (UnitAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Comparison.QuotientImage as QI
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.ImageQuotientMap as IQM
import HopfInvariantOne.Algebra.MayNormalizedFiltration as F

Lower : ℕ → ℕ → AbGroup ℓ-zero
Lower zero n = UnitAbGroup
Lower (suc p) n = F.Filtered p n

lowerInclusion : (p n : ℕ) → AbGroupHom (Lower p n) (F.Filtered p n)
lowerInclusion zero n = trivGroupHom
lowerInclusion (suc p) n = F.enlarge p (suc p) ≤-sucℕ n

module Quotient (p n : ℕ) = QI.ImageQuotient (Lower p n) (F.Filtered p n) (lowerInclusion p n)

Gr : ℕ → ℕ → AbGroup ℓ-zero
Gr p n = Quotient.Quotient p n

lowerDifferential : (p n : ℕ) → AbGroupHom (Lower p n) (Lower p (suc n))
lowerDifferential zero n = trivGroupHom
lowerDifferential (suc p) n = F.d p n

d-square : (p n : ℕ) (x : Lower p n .fst)
  → lowerInclusion p (suc n) .fst (lowerDifferential p n .fst x)
    ≡ F.d p n .fst (lowerInclusion p n .fst x)
d-square zero n x = sym (IsGroupHom.pres1 (F.d 0 n .snd))
d-square (suc p) n = F.enlarge-d p (suc p) ≤-sucℕ n

module Differential (p n : ℕ) = IQM.Construction
  (Lower p n) (F.Filtered p n) (Lower p (suc n)) (F.Filtered p (suc n))
  (lowerInclusion p n) (lowerInclusion p (suc n))
  (lowerDifferential p n) (F.d p n) (d-square p n)

d : (p n : ℕ) → AbGroupHom (Gr p n) (Gr p (suc n))
d p n = Differential.hom p n

d-on-class : (p n : ℕ) (x : F.Filtered p n .fst)
  → d p n .fst (Quotient.class p n x) ≡ Quotient.class p (suc n) (F.d p n .fst x)
d-on-class p n x = refl

d-squared : (p n : ℕ) (x : Gr p n .fst)
  → d p (suc n) .fst (d p n .fst x) ≡ AbGroupStr.0g (Gr p (suc (suc n)) .snd)
d-squared p n = SQ.elimProp (λ _ → Quotient.Qg.is-set p (suc (suc n)) _ _)
  (λ x → cong (Quotient.class p (suc (suc n))) (F.d-squared p n x))

lower-class-zero : (p n : ℕ) (x : Lower p n .fst)
  → Quotient.class p n (lowerInclusion p n .fst x) ≡ Quotient.Qg.0g p n
lower-class-zero p n x = Quotient.image→class-zero p n (lowerInclusion p n .fst x) PT.∣ x , refl ∣₁

complex : (p n : ℕ) → HC.ShortComplex ℓ-zero
complex p n .HC.ShortComplex.Incoming = Gr p n
complex p n .HC.ShortComplex.Middle = Gr p (suc n)
complex p n .HC.ShortComplex.Outgoing = Gr p (suc (suc n))
complex p n .HC.ShortComplex.incoming = d p n
complex p n .HC.ShortComplex.outgoing = d p (suc n)
complex p n .HC.ShortComplex.square-zero = d-squared p n

module Cohomology (p n : ℕ) = HC.Construction (complex p n)

-- The second index n denotes cohomological degree n+1.
FirstPagePositive : ℕ → ℕ → AbGroup ℓ-zero
FirstPagePositive p n = Cohomology.Homology p n
