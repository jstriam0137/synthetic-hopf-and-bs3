{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayFirstPageGenerators where

-- Actual nonzero first-page classes represented by all binary Milnor
-- generators. The indices (n,k) mean ξ_(n+1)^(2^k), corresponding to
-- the directed edge k → k+n+1. No basis or polynomial-ring
-- classification of the first page is asserted here.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; <-irrefl)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Bool.Properties using (¬true→false)
open import Cubical.Data.Empty using (⊥; isProp⊥)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Tactics.CommRingSolver using (solve!)
import Cubical.HITs.FreeComMonoids.Base as FCM
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorPolynomial as MP
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorCodegeneracies as Deg
import HopfInvariantOne.Algebra.MilnorNormalized as Normalized
import HopfInvariantOne.Algebra.MilnorGenerators as Generators
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayFilteredMap as BinaryMap
import HopfInvariantOne.Algebra.MayPrimitiveRemainder as Remainder
import HopfInvariantOne.Algebra.MayNormalizedFiltration as Filtered
import HopfInvariantOne.Algebra.MayNormalizedGraded as Graded
import HopfInvariantOne.Algebra.PolynomialCoefficients as Coefficients

module One = MP.Slots (Fin.Fin 1)
module Two = MP.Slots (Fin.Fin 2)
module F⁰ = CF.CharacteristicTwo (Full.C 0) (Full.two-zero 0)
module F¹ = CF.CharacteristicTwo (Full.C 1) (Full.two-zero 1)
module F² = CF.CharacteristicTwo (Full.C 2) (Full.two-zero 2)
module R² = CommRingStr (Full.C 2 .snd)
module M = Filtration.Construction 1
module Evaluation = BinaryMap.Evaluation 1
module Rem = Remainder.At 2
module Coefficient = Coefficients.Construction M.W.Variable M.W.variable-discrete

lowerWeight : ℕ → ℕ
lowerWeight n = n + n

generatorWeight : ℕ → ℕ
generatorWeight n = suc (lowerWeight n)

atomMonomial : ℕ → ℕ → M.W.M.Monomial
atomMonomial n k = M.W.M.power FCM.⟦ Fin.zero , n ⟧ (CF.twoPower k)

atom : ℕ → ℕ → Full.C 1 .fst
atom n k = F¹.frobenius k (One.ξ Fin.zero (suc n))

atom-normalized : (n k : ℕ) → Normalized.Normalized 1 (atom n k)
atom-normalized n k Fin.zero =
  CF.HomPowers.preserves-frobenius (Deg.codegeneracy 0 Fin.zero) k (One.ξ Fin.zero (suc n))
  ∙ IsCommRingHom.pres0 (F⁰.frobeniusHom k .snd)

normalizedAtom : (n k : ℕ) → Normalized.N 1 .fst
normalizedAtom n k = atom n k , funExt (atom-normalized n k)

atom-bound : (n k : ℕ) → M.Level.discard (generatorWeight n) .fst (atom n k) ≡ M.R.0r
atom-bound n k = cong (M.Level.discard (generatorWeight n) .fst)
    (sym (Evaluation.monomial-frobenius FCM.⟦ Fin.zero , n ⟧ k))
  ∙ M.binary-generator (Fin.zero , n) k .snd

filteredAtom : (n k : ℕ) → Filtered.Filtered (generatorWeight n) 1 .fst
filteredAtom n k = normalizedAtom n k , atom-bound n k

private
  cancellation : (a b r : Full.C 2 .fst)
    → b R².+ (((a R².+ b) R².+ r) R².+ (a R².+ R².0r)) ≡ r
  cancellation a b r = rearrange ∙ cong (R²._+_ r) (F².double-zero (a R².+ b)) ∙ R².+IdR r
    where
    rearrange : b R².+ (((a R².+ b) R².+ r) R².+ (a R².+ R².0r))
      ≡ r R².+ ((a R².+ b) R².+ (a R².+ b))
    rearrange = solve! (Full.C 2)

  outer-left : (n k : ℕ) → Full.face 1 Fin.zero .fst (atom n k) ≡ F².frobenius k (Two.ξ Fin.one (suc n))
  outer-left n k = CF.HomPowers.preserves-frobenius (Full.face 1 Fin.zero) k (One.ξ Fin.zero (suc n))

  outer-right : (n k : ℕ) → Full.face 1 Fin.two .fst (atom n k) ≡ F².frobenius k (Two.ξ Fin.zero (suc n))
  outer-right n k = CF.HomPowers.preserves-frobenius (Full.face 1 Fin.two) k (One.ξ Fin.zero (suc n))

  middle : (n k : ℕ) → Full.face 1 Fin.one .fst (atom n k)
    ≡ (F².frobenius k (Two.ξ Fin.zero (suc n)) R².+ F².frobenius k (Two.ξ Fin.one (suc n)))
        R².+ Rem.binaryRemainder Fin.zero Fin.one n k .fst
  middle n k = CF.HomPowers.preserves-frobenius (Full.face 1 Fin.one) k (One.ξ Fin.zero (suc n))
    ∙ Rem.binary-decomposition Fin.zero Fin.one n k

boundary-remainder : (n k : ℕ)
  → Full.d 1 .fst (atom n k) ≡ Rem.binaryRemainder Fin.zero Fin.one n k .fst
boundary-remainder n k =
  (λ t → outer-left n k t R².+ (middle n k t R².+ (outer-right n k t R².+ R².0r)))
  ∙ cancellation (F².frobenius k (Two.ξ Fin.zero (suc n)))
      (F².frobenius k (Two.ξ Fin.one (suc n))) (Rem.binaryRemainder Fin.zero Fin.one n k .fst)

lowerBoundary : (n k : ℕ) → Filtered.Filtered (lowerWeight n) 2 .fst
lowerBoundary n k = Normalized.d 1 .fst (normalizedAtom n k) ,
  (cong (Filtered.F.Level.discard 2 (lowerWeight n) .fst) (boundary-remainder n k)
    ∙ Rem.binaryRemainder Fin.zero Fin.one n k .snd)

gradedAtom : (n k : ℕ) → Graded.Gr (generatorWeight n) 1 .fst
gradedAtom n k = Graded.Quotient.class (generatorWeight n) 1 (filteredAtom n k)

gradedAtom-closed : (n k : ℕ)
  → Graded.d (generatorWeight n) 1 .fst (gradedAtom n k) ≡ Graded.Quotient.Qg.0g (generatorWeight n) 2
gradedAtom-closed n k = Graded.Quotient.image→class-zero (generatorWeight n) 2
  (Filtered.d (generatorWeight n) 1 .fst (filteredAtom n k))
  PT.∣ lowerBoundary n k , kerGroup≡ (Filtered.discard (generatorWeight n) 2) refl ∣₁

private
  excluded : (n k : ℕ) → M.within (lowerWeight n) (atomMonomial n k) ≡ false
  excluded n k = ¬true→false (M.within (lowerWeight n) (atomMonomial n k))
    (λ chosen → <-irrefl (subst (_≤ lowerWeight n)
      (M.W.weight-binary-generator (Fin.zero , n) k) (M.within-sound (lowerWeight n) (atomMonomial n k) chosen)))

  select-atom-zero : (n k : ℕ) → M.select (lowerWeight n) .fst (atom n k) ≡ M.R.0r
  select-atom-zero n k = cong (M.select (lowerWeight n) .fst)
      (sym (Evaluation.monomial-frobenius FCM.⟦ Fin.zero , n ⟧ k))
    ∙ M.S.select-excluded (M.within (lowerWeight n)) (atomMonomial n k) (excluded n k)

  not-lower : (n k : ℕ) (y : Filtered.Filtered (lowerWeight n) 1 .fst)
    → y .fst .fst ≡ atom n k → ⊥
  not-lower n k y equal = Coefficient.monomial-nonzero (atomMonomial n k)
    (Evaluation.monomial-frobenius FCM.⟦ Fin.zero , n ⟧ k
     ∙ sym equal
     ∙ sym (M.Level.fixed (lowerWeight n) (Filtered.asFiltered (lowerWeight n) 1 .fst y))
     ∙ cong (M.select (lowerWeight n) .fst) equal ∙ select-atom-zero n k)

gradedAtom-nonzero : (n k : ℕ) → gradedAtom n k ≡ Graded.Quotient.Qg.0g (generatorWeight n) 1 → ⊥
gradedAtom-nonzero n k equality = PT.rec isProp⊥
  (λ { (y , witness) → not-lower n k y (cong (λ z → z .fst .fst) witness) })
  (Graded.Quotient.class-zero→image (generatorWeight n) 1 (filteredAtom n k) equality)

private
  filtered-d₀-zero : (p : ℕ) (x : Filtered.Filtered p 0 .fst)
    → Filtered.d p 0 .fst x ≡ AbGroupStr.0g (Filtered.Filtered p 1 .snd)
  filtered-d₀-zero p x = kerGroup≡ (Filtered.discard p 1)
    (kerGroup≡ (Normalized.Normalized.tests 1) (Generators.d₀-zero (x .fst .fst)))

graded-d₀-zero : (p : ℕ) (x : Graded.Gr p 0 .fst)
  → Graded.d p 0 .fst x ≡ Graded.Quotient.Qg.0g p 1
graded-d₀-zero p = SQ.elimProp (λ _ → Graded.Quotient.Qg.is-set p 1 _ _)
  (λ x → cong (Graded.Quotient.class p 1) (filtered-d₀-zero p x))

generatorCycle : (n k : ℕ) → Graded.Cohomology.Cycles (generatorWeight n) 0 .fst
generatorCycle n k = gradedAtom n k , gradedAtom-closed n k

generatorClass : (n k : ℕ) → Graded.FirstPagePositive (generatorWeight n) 0 .fst
generatorClass n k = Graded.Cohomology.class (generatorWeight n) 0 (generatorCycle n k)

generator-class-nonzero : (n k : ℕ)
  → generatorClass n k ≡ Graded.Cohomology.Hg.0g (generatorWeight n) 0 → ⊥
generator-class-nonzero n k equality = PT.rec isProp⊥
  (λ { (x , witness) → gradedAtom-nonzero n k
    (sym (cong fst witness) ∙ graded-d₀-zero (generatorWeight n) x) })
  (Graded.Cohomology.class-zero→image (generatorWeight n) 0 (generatorCycle n k) equality)
