{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenUpperCharts where

-- The two last stabilization extensions split over the same
-- stable coordinates. The first factor in each chart is generated
-- by a desuspension of W₁₉. The odd stable complement is retained.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (Period)
open import ChosenCharts using (C; _⊕_)
open import EighteenUpperColumns
open import EighteenSuspensionKernels
open import EighteenUpperSection using (Section; exists)
open import HigherBinary using (module Stem18)
import SplitPrimaryLifts
import EighteenMarked as Marks
import EighteenBinarySection as Stable

Model = (C 8 ⊕ C 2) ⊕ Stem18.L
module S = GroupStr (snd Model)
private
  module L = GroupStr (snd Stem18.L)

  abstract
    onto₁₈ : isSurjective stabilize₁₈
    onto₁₈ = compSurjective E₁₈ E₁₉ eighteen Nineteen.suspension-onto

    onto₁₇ : isSurjective stabilize₁₇
    onto₁₇ = compSurjective E₁₇ stabilize₁₈ seventeen onto₁₈

    twice : (x : fst Stem18.L) → fst (fst Stem18.twice) x ≡ x L.· x
    twice x = Σ≡Prop (λ _ → T.squash₁) refl

module With (x : fst A₁₇) (p : fst from-seventeen x ≡ w) (s : Section) where
  private
    module K = At₁₇ x p using (chart; first)
    module H = At₁₈ (fst E₁₇ x) p using (chart; first)
    f = compGroupHom (GroupEquiv→GroupHom Marks.chart) (fst s)

    abstract
      bound₁₇ : (v : fst A₁₇) → isInKer stabilize₁₇ v → Period 8 A₁₇ v
      bound₁₇ v q = cong fst (Chart.period 7 (kerGroup stabilize₁₇) K.chart (v , q))

      bound₁₈ : (v : fst A₁₈) → isInKer stabilize₁₈ v → Period 4 A₁₈ v
      bound₁₈ v q = cong fst (Chart.period 3 (kerGroup stabilize₁₈) H.chart (v , q))

    module A = SplitPrimaryLifts.Dyadic 3 (π'-comm 33 {A = S₊∙ 17})
      stabilize₁₇ onto₁₇ K.chart bound₁₇ (Stable.sphere 0) Stem18.twice twice f
      (λ v → snd s (fst (fst Marks.chart) v))
    module B = SplitPrimaryLifts.Dyadic 2 (π'-comm 34 {A = S₊∙ 18})
      stabilize₁₈ onto₁₈ H.chart bound₁₈ (Stable.sphere 0) Stem18.twice twice (compGroupHom f E₁₇)
      (λ v → snd s (fst (fst Marks.chart) v))

  on₁₇ : GroupEquiv (C 8 ⊕ Model) A₁₇
  on₁₇ = A.chart

  on₁₈ : GroupEquiv (C 4 ⊕ Model) A₁₈
  on₁₈ = B.chart

  abstract
    generator₁₇ : fst (fst on₁₇) (fone , S.1g) ≡ x
    generator₁₇ = A.kernel fone ∙ K.first

    generator₁₈ : fst (fst on₁₈) (fone , S.1g) ≡ fst E₁₇ x
    generator₁₈ = B.kernel fone ∙ H.first

    suspension : (a : fst (C 8 ⊕ C 2)) →
      fst E₁₇ (fst (fst on₁₇) (GroupStr.1g (snd (C 8)) , a , L.1g)) ≡
      fst (fst on₁₈) (GroupStr.1g (snd (C 4)) , a , L.1g)
    suspension a = cong (fst E₁₇) (A.primary a) ∙ sym (B.primary a)

  open A public using () renaming (projects to stable₁₇)
  open B public using () renaming (projects to stable₁₈)

abstract
  both : T.∥ GroupEquiv (C 8 ⊕ Model) A₁₇ × GroupEquiv (C 4 ⊕ Model) A₁₈ ∥₁
  both = T.map2 (λ { (x , p) s → With.on₁₇ x p s , With.on₁₈ x p s }) (upper w) exists

  thirty-five-seventeen : T.∥ GroupEquiv (C 8 ⊕ ((C 8 ⊕ C 2) ⊕ Stem18.L)) A₁₇ ∥₁
  thirty-five-seventeen = T.map fst both

  thirty-six-eighteen : T.∥ GroupEquiv (C 4 ⊕ ((C 8 ⊕ C 2) ⊕ Stem18.L)) A₁₈ ∥₁
  thirty-six-eighteen = T.map snd both
