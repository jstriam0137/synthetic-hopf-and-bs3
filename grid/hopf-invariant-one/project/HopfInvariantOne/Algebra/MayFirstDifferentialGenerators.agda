{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayFirstDifferentialGenerators where

-- Compute the genuine first May differential on every named binary
-- generator. The output is represented by the actual ordered sum of
-- interval splittings in the Milnor polynomial cobar complex.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorProjection as Projection
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorConcatenation as Concat
import HopfInvariantOne.Algebra.MilnorCoassociativity as CA
import HopfInvariantOne.Algebra.MilnorConvolution as Conv
import HopfInvariantOne.Algebra.MayNormalizedFiltration as F
import HopfInvariantOne.Algebra.MayNormalizedGraded as G
import HopfInvariantOne.Algebra.MayFirstPageGenerators as Gen
import HopfInvariantOne.Algebra.MayNormalizedWeightSlices as Slices
import HopfInvariantOne.Algebra.MayFirstDifferential as Differential

module At (n k : ℕ) where
  p = Gen.lowerWeight n
  module S = Slices.Positive p 1
  module Upper = AbGroupStr (F.Filtered (suc p) 2 .snd)
  module H = G.Cohomology p 1

  private
    section-polynomial : Differential.AtWeight.section p 1 .fst (Gen.gradedAtom n k) .fst .fst ≡ Gen.atom n k
    section-polynomial = cong (Gen.M.S.select S.exact .fst)
        (sym (Gen.Evaluation.monomial-frobenius FCM.⟦ Fin.zero , n ⟧ k))
      ∙ Gen.M.S.select-included S.exact (Gen.atomMonomial n k)
          (S.exact-complete (Gen.atomMonomial n k) (Gen.M.W.weight-binary-generator (Fin.zero , n) k))
      ∙ Gen.Evaluation.monomial-frobenius FCM.⟦ Fin.zero , n ⟧ k

  section-on-atom : Differential.AtWeight.section p 1 .fst (Gen.gradedAtom n k) ≡ Gen.filteredAtom n k
  section-on-atom = kerGroup≡ (F.discard (suc p) 1) (kerGroup≡ (MN.Normalized.tests 1) section-polynomial)

  connecting-on-atom : Differential.AtWeight.connecting p 1 .fst (Gen.gradedAtom n k) ≡ Gen.lowerBoundary n k
  connecting-on-atom = kerGroup≡ (F.discard p 2) (cong fst included-computation)
    where
    included-computation : G.lowerInclusion (suc p) 2 .fst
        (Differential.AtWeight.connecting p 1 .fst (Gen.gradedAtom n k))
      ≡ F.d (suc p) 1 .fst (Gen.filteredAtom n k)
    included-computation = Differential.AtWeight.connecting-image p 1 (Gen.gradedAtom n k)
      ∙ cong (Upper._+_ (F.d (suc p) 1 .fst
          (Differential.AtWeight.section p 1 .fst (Gen.gradedAtom n k))))
          (cong (Differential.AtWeight.section p 2 .fst) (Gen.gradedAtom-closed n k)
            ∙ IsGroupHom.pres1 (Differential.AtWeight.section p 2 .snd))
      ∙ Upper.+IdR _ ∙ cong (F.d (suc p) 1 .fst) section-on-atom

  lowerBoundary-closed : F.d p 2 .fst (Gen.lowerBoundary n k) ≡ AbGroupStr.0g (F.Filtered p 3 .snd)
  lowerBoundary-closed = kerGroup≡ (F.discard p 3) (MN.d-squared 1 (Gen.normalizedAtom n k))

  lowerCycle : H.Cycles .fst
  lowerCycle = G.Quotient.class p 2 (Gen.lowerBoundary n k) ,
    (G.d-on-class p 2 (Gen.lowerBoundary n k)
      ∙ cong (G.Quotient.class p 3) lowerBoundary-closed
      ∙ IsGroupHom.pres1 (G.Quotient.classHom p 3 .snd))

  generator-computation : Differential.d₁ p 0 .fst (Gen.generatorClass n k) ≡ H.class lowerCycle
  generator-computation = cong H.class (H.cycle≡
    (cong (G.Quotient.class p 2) connecting-on-atom))

module R = Gen.R²
module Frob = Gen.F²
module Convolution = Conv.Construction (Full.C 2) (Full.two-zero 2)

-- In tail (n,i), the unshifted left length descends from n to 1,
-- while the right length ascends from i+1. The original generator
-- is recovered at i=0. Each summand is upper interval | lower interval.
edgeTail : ℕ → ℕ → ℕ → Full.C 2 .fst
edgeTail zero i k = R.0r
edgeTail (suc n) i k = Concat.concatenate 1 1 (Gen.atom n (k + suc i)) (Gen.atom i k)
  R.+ edgeTail n (suc i) k

private
  term-image : (n i k : ℕ)
    → Frob.frobenius k ((Gen.Two.ξ Fin.zero (suc n) Gen.Rem.E.^ Projection.twoPower (suc i))
        R.· Gen.Two.ξ Fin.one (suc i))
      ≡ Concat.concatenate 1 1 (Gen.atom n (k + suc i)) (Gen.atom i k)
  term-image n i k = Frob.frobenius-multiplicative k
      (Gen.Two.ξ Fin.zero (suc n) Gen.Rem.E.^ Projection.twoPower (suc i))
      (Gen.Two.ξ Fin.one (suc i))
    ∙ cong₂ R._·_
        (cong (Frob.frobenius k) (CA.Powers.power-as-frobenius (Full.C 2) (suc i) (Gen.Two.ξ Fin.zero (suc n)))
          ∙ Convolution.frobenius-compose k (suc i) (Gen.Two.ξ Fin.zero (suc n))) refl
    ∙ sym (cong₂ R._·_
        (CF.HomPowers.preserves-frobenius (Concat.leftHom 1 1) (k + suc i) (Gen.One.ξ Fin.zero (suc n)))
        (CF.HomPowers.preserves-frobenius (Concat.rightHom 1 1) k (Gen.One.ξ Fin.zero (suc i))))

  tail-image : (n i k : ℕ)
    → Frob.frobenius k (Gen.Rem.reducedTail Fin.zero Fin.one n (suc i)) ≡ edgeTail n i k
  tail-image zero i k = IsCommRingHom.pres0 (Frob.frobeniusHom k .snd)
  tail-image (suc n) i k = Frob.frobenius-additive k
      ((Gen.Two.ξ Fin.zero (suc n) Gen.Rem.E.^ Projection.twoPower (suc i)) R.· Gen.Two.ξ Fin.one (suc i))
      (Gen.Rem.reducedTail Fin.zero Fin.one n (suc (suc i)))
    ∙ cong₂ R._+_ (term-image n i k) (tail-image n (suc i) k)

boundary-edge-sum : (n k : ℕ) → Full.d 1 .fst (Gen.atom n k) ≡ edgeTail n 0 k
boundary-edge-sum n k = Gen.boundary-remainder n k ∙ tail-image n 0 k

module EdgeRepresentative (n k : ℕ) where
  p = Gen.lowerWeight n
  module H = G.Cohomology p 1
  module Computation = At n k

  representative : F.Filtered p 2 .fst
  representative =
    (edgeTail n 0 k , funExt (subst (MN.Normalized 2) (boundary-edge-sum n k)
      (MN.normal 2 (Gen.lowerBoundary n k .fst)))) ,
    (cong (F.F.Level.discard 2 p .fst) (sym (boundary-edge-sum n k)) ∙ Gen.lowerBoundary n k .snd)

  lower-equal : Gen.lowerBoundary n k ≡ representative
  lower-equal = kerGroup≡ (F.discard p 2) (kerGroup≡ (MN.Normalized.tests 2) (boundary-edge-sum n k))

  cycle : H.Cycles .fst
  cycle = G.Quotient.class p 2 representative ,
    (cong (G.d p 2 .fst) (sym (cong (G.Quotient.class p 2) lower-equal)) ∙ Computation.lowerCycle .snd)

  d₁-generator-edge-sum : Differential.d₁ p 0 .fst (Gen.generatorClass n k) ≡ H.class cycle
  d₁-generator-edge-sum = Computation.generator-computation
    ∙ cong H.class (H.cycle≡ (cong (G.Quotient.class p 2) lower-equal))

adjacent-d₁-zero : (k : ℕ)
  → Differential.d₁ 0 0 .fst (Gen.generatorClass 0 k) ≡ G.Cohomology.Hg.0g 0 1
adjacent-d₁-zero k = EdgeRepresentative.d₁-generator-edge-sum 0 k
  ∙ cong (G.Cohomology.class 0 1) (G.Cohomology.cycle≡ 0 1
      (cong (G.Quotient.class 0 2) (kerGroup≡ (F.discard 0 2) (kerGroup≡ (MN.Normalized.tests 2) refl))
        ∙ IsGroupHom.pres1 (G.Quotient.classHom 0 2 .snd)))
  ∙ IsGroupHom.pres1 (G.Cohomology.classHom 0 1 .snd)
