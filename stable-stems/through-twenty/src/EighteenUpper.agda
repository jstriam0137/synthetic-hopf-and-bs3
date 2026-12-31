{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenUpper where

-- The improved rank bound uses the original primary splitting.
-- It applies in particular to the projection on which 4ν* was
-- already proved nonzero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat.Base using (ℕ)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemThree.FiniteFamilyBound using (Bound; image-surjection; isPropImageBound)
open import StableStems.Range using (module Stem)
open import StableTower using (exists₁₂)
open import ReadPrimary using (Primary)
open import PrimaryRange using (Estimate)
open import HigherBinary using (module Stem18)
open import HigherSections using (module Section18)
open import SeparatedQuotients using (bounded)
import SpectrumCharts
import SixteenSource
import EighteenEstimate

module A = Stem 18
module P = Stem18.Sphere 26
private module L = GroupStr (snd Stem18.L)

abstract
  estimate : Estimate (A.G 26) 4
  estimate f sep = T.rec (isPropImageBound 16 (fst f)) (λ t →
    EighteenEstimate.Over.In.bound t f sep (SixteenSource.Over.source t)) exists₁₂

  binary : Bound 16 (fst Stem18.K)
  binary = image-surjection (fst P.binary)
    (λ x → T.∣ fst P.put x , cong fst (retEq (fst P.chart) (x , L.1g)) ∣₁)
    (estimate P.binary (bounded 6 P.binary (λ x → Stem18.exponent (fst P.binary x))))

  sphere : (k : ℕ) → Bound 16 (Σ[ x ∈ fst (A.G k) ] Primary (A.G k) x)
  sphere k = Stem18.Sphere.R.bound k binary

  section : (k : ℕ) → Bound 16 (Σ[ x ∈ fst (SpectrumCharts.G 18 k) ] Primary (SpectrumCharts.G 18 k) x)
  section k = Section18.R.bound k binary
