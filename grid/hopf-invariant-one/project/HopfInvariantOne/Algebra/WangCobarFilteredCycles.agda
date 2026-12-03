{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangCobarFilteredCycles where

-- At cohomological degree three, cancelling a boundary in the graded
-- piece lowers the representative of the same actual cobar class.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Comparison.Homology as HC
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as Split
import HopfInvariantOne.Algebra.MayBigradedSlices as Slices
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.WangMayEvenWeights as Even
import HopfInvariantOne.Algebra.MayWeightZero as Zero

module InDegree (d : ℕ) where
  module F = May.InDegree.Filtration d
  module A = May.InDegree.Associated d
  module H = BG.Cohomology d 2

  complex : ℕ → HC.ShortComplex ℓ-zero
  complex w .HC.ShortComplex.Incoming = F.Filtered w 2
  complex w .HC.ShortComplex.Middle = F.Filtered w 3
  complex w .HC.ShortComplex.Outgoing = F.Filtered w 4
  complex w .HC.ShortComplex.incoming = F.d w 2
  complex w .HC.ShortComplex.outgoing = F.d w 3
  complex w .HC.ShortComplex.square-zero = F.d-squared w 2

  module K (w : ℕ) = HC.Construction (complex w)

  actualCycle : (w : ℕ) → AbGroupHom (K.Cycles w) H.Cycles
  actualCycle w .fst x = x .fst .fst , cong fst (x .snd)
  actualCycle w .snd = makeIsGroupHom λ _ _ → H.cycle≡ refl

  actual : (w : ℕ) → AbGroupHom (K.Cycles w) H.Homology
  actual w = compGroupHom (actualCycle w) H.classHom

  gradedCycle : (w : ℕ) → AbGroupHom (K.Cycles w) (A.Cohomology.Cycles w 2)
  gradedCycle w .fst x = A.Quotient.class w 3 (x .fst) , cong (A.Quotient.class w 4) (x .snd)
  gradedCycle w .snd = makeIsGroupHom λ _ _ → A.Cohomology.cycle≡ w 2 refl

  leading : (w : ℕ) → AbGroupHom (K.Cycles w) (A.FirstPagePositive w 2)
  leading w = compGroupHom (gradedCycle w) (A.Cohomology.classHom w 2)

  module Step (p : ℕ) where
    private
      w = suc p
      project = A.Quotient.classHom w 3
      module M = A.Quotient.Qg w 3
    reduce : (x : K.Cycles w .fst) → leading w .fst x ≡ A.Cohomology.Hg.0g w 2
      → PT.∥ Σ[ y ∈ K.Cycles p .fst ] actual w .fst x ≡ actual p .fst y ∥₁
    reduce x z = PT.rec PT.squash₁ remove
      (A.Cohomology.class-zero→image w 2 (gradedCycle w .fst x) z)
      where
      remove : Σ[ b ∈ A.Gr w 2 .fst ] A.Cohomology.boundaryHom w 2 .fst b ≡ gradedCycle w .fst x
        → PT.∥ Σ[ y ∈ K.Cycles p .fst ] actual w .fst x ≡ actual p .fst y ∥₁
      remove (b , db) = PT.map finish (A.Quotient.class-zero→image w 3 (rest .fst) drops)
        where
        c = Split.InDegree.AtWeight.section d p 2 .fst b
        boundary = K.boundaryHom w .fst c
        rest = K.Zg._-_ w x boundary
        shadow : project .fst (boundary .fst) ≡ project .fst (x .fst)
        shadow = sym (A.d-on-class w 2 c) ∙ cong (A.d w 2 .fst) (Slices.Positive.Result.section-project d p 2 b) ∙ cong fst db
        drops : project .fst (rest .fst) ≡ M.0g
        drops = IsGroupHom.pres· (project .snd) (x .fst) (K.Mg.-_ w (boundary .fst))
          ∙ cong (M._+_ (project .fst (x .fst))) (IsGroupHom.presinv (project .snd) (boundary .fst) ∙ cong M.-_ shadow)
          ∙ M.+InvR (project .fst (x .fst))
        exact : actual w .fst boundary ≡ H.Hg.0g
        exact = H.image→class-zero (actualCycle w .fst boundary) PT.∣ c .fst , H.cycle≡ refl ∣₁
        subtract : actual w .fst rest ≡ actual w .fst x
        subtract = IsGroupHom.pres· (actual w .snd) x (K.Zg.-_ w boundary)
          ∙ cong (H.Hg._+_ (actual w .fst x)) (IsGroupHom.presinv (actual w .snd) boundary
            ∙ cong H.Hg.-_ exact ∙ GroupTheory.inv1g (AbGroup→Group H.Homology))
          ∙ H.Hg.+IdR _
        finish : Σ[ y ∈ F.Filtered p 3 .fst ] A.lowerInclusion w 3 .fst y ≡ rest .fst
          → Σ[ z ∈ K.Cycles p .fst ] actual w .fst x ≡ actual p .fst z
        finish (y , eq) = lowerCycle , (sym subtract ∙ cong H.class (H.cycle≡ (sym (cong fst eq))))
          where
          lowerCycle : K.Cycles p .fst
          lowerCycle = y , kerGroup≡ (F.discard p 4)
            (cong (BG.d d 3 .fst) (cong fst eq) ∙ cong fst (rest .snd))

    lower-zero : ((y : K.Cycles p .fst) → actual p .fst y ≡ H.Hg.0g)
      → (x : K.Cycles w .fst) → leading w .fst x ≡ A.Cohomology.Hg.0g w 2 → actual w .fst x ≡ H.Hg.0g
    lower-zero low x eq = PT.rec (H.Hg.is-set _ _) (λ { (y , same) → same ∙ low y }) (reduce x eq)

  weight-zero : (x : K.Cycles 0 .fst) → actual 0 .fst x ≡ H.Hg.0g
  weight-zero x = cong H.class (H.cycle≡ (cong fst (Zero.InDegree.filtered-zero d 2 (x .fst)))) ∙ IsGroupHom.pres1 (H.classHom .snd)

  weight-one : (x : K.Cycles 1 .fst) → actual 1 .fst x ≡ H.Hg.0g
  weight-one x = Step.lower-zero 0 weight-zero x (isContr→isProp (Even.InDegree.weight-one d) _ _)

  weight-two : (x : K.Cycles 2 .fst) → actual 2 .fst x ≡ H.Hg.0g
  weight-two x = Step.lower-zero 1 weight-one x (isContr→isProp (Even.InDegree.even-first d 0) _ _)
