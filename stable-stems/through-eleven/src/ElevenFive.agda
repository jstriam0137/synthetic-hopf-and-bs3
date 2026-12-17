{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenFive where

-- π₁₆(S⁵) ≃ C₂ × C₂ × C₅₀₄. The two unstable classes are the
-- suspensions of q η₇ σ₈ and q ε₇, with q the quaternionic projection.
-- Every lift of the stable generator splits the quotient.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import SuspensionComposition using (iterate)
open import EleventhDescent using (A; E₅)
open import ElevenStability using (stabilize; onto)
open import ThreeByThree using (Period)
open import KleinKernel using (Klein; module Split)
import EtaTop
import FifthImage
import EleventhFifthKernel
import SixthNonzero
import SixthCriterion
import NineNu
import ElevenLowExponent
import ElevenComplete as C
open IsGroupHom

first-class second-class : fst A
first-class = EtaTop.target
second-class = SixthNonzero.lift

private
  abstract
    order : Period 2 A first-class
    order = EleventhFifthKernel.killed first-class FifthImage.killed

    first-zero : (x : fst A) → isInKer E₅ x → isInKer stabilize x
    first-zero x p = cong (fst (iterate 16 5 7)) p ∙ pres1 (snd (iterate 16 5 7))

    second-zero : (x : fst A) → fst E₅ x ≡ SixthCriterion.wν² → isInKer stabilize x
    second-zero x p = cong (fst (iterate 16 5 7)) p
      ∙ cong (fst (iterate 17 6 6)) SixthCriterion.killed ∙ pres1 (snd (iterate 17 6 6))

    cases : (x : fst A) → isInKer stabilize x →
      T.∥ isInKer E₅ x ⊎ (fst E₅ x ≡ fst E₅ second-class) ∥₁
    cases x p = T.map (Sum.map (λ q → q) (λ q → q ∙ sym SixthNonzero.marked))
      (transport (SixthCriterion.kernel (fst E₅ x)) (NineNu.reflect x p))

  module K = Split {G = A} {J = EleventhDescent.B} {Y = ElevenStability.Stable}
    (π'-comm 14 {A = S₊∙ 5}) E₅ stabilize first-class second-class
    order SixthNonzero.order FifthImage.nonzero SixthNonzero.live FifthImage.killed
    (first-zero first-class FifthImage.killed) (second-zero second-class SixthNonzero.marked)
    FifthImage.kernel cases

kernel : GroupEquiv Klein (kerGroup stabilize)
kernel = K.kernel

Factors = DirProd Klein (ℤGroup/ 504)

Generator : C.Candidate → C.Root → Type₀
Generator d w = Σ[ g ∈ fst A ] fst stabilize g ≡ C.generator d w

generators : (d : C.Candidate) (w : C.Root) → T.∥ Generator d w ∥₁
generators d w = onto (C.generator d w)

module Marked (d : C.Candidate) (w : C.Root) (g : Generator d w) where
  open K.Cycle 502 (C.chart d w) (fst g) (ElevenLowExponent.five (fst g))
    (snd g ∙ sym (C.one d w)) public using (chart; first; second; last; projection)

classified : T.∥ GroupEquiv Factors A ∥₁
classified = T.rec T.squash₁ (λ d → T.rec T.squash₁
  (λ w → T.map (Marked.chart d w) (generators d w)) C.roots) C.exists
