{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSevenAxis where

-- Precomposing σ′μ with η gives an involution killed by E².
-- Its chosen James invariant is μη², the involution of stem eleven.
open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (isSetGroupHom)
open import ThreeByThree using (Period)
open import RelativeMultiple using (Killed)
open import HopfLiftDesuspension using (suspend-composite-at)
open import LowProducts using (η)
open import SeventeenEighthPassage using (A₇; E²)
open import SixteenSelectedCharts using (σ′μ; by-nine; mark)
open import SevenFibreHopf using (H)
open import MuProduct using (Eleven; μη²; again; module Right)
import SevenRestriction as R
import SelectedJamesPairs
import MarkedNullHopf as Null
import MuClassification as M
import TenthComplete as Ten
import TenthMarks
import MuProduct
import LoopHopf
import SevenEvenComposite as Double
import ElevenExponent
open IsGroupHom

private
  module James = SelectedJamesPairs.At.With 4 R.encode R.one R.u R.letter
    using (module On; module Value)
  module Old = James.Value isSetGroupHom (λ h _ → H h 21) using (computes)
  module New = James.Value isSetGroupHom (λ h _ → H h 22) using (computes; value)
  module J = LoopHopf.Between (S₊∙ 6) (S₊∙ 12) using (module Right)
  η₇ = Right.by-η (S₊∙ 7) 20
  η₉ = Right.by-η (S₊∙ 9) 22
  η₁₃ = Right.by-η (S₊∙ 13) 20

  abstract
    next : fst again TenthMarks.μη ≡ μη²
    next = T.rec (S.squash₂ _ _) (λ c → cong (fst again) (Null.Eta.computes c)
      ∙ sym (MuProduct.μη²-computes c)) M.exists

    commute : (x : π' 23 (S₊∙ 7)) → fst E² (fst η₇ x) ≡ fst η₉ (fst Double.E² x)
    commute = S.elim (λ _ → S.isSetPathImplicit) λ f → cong S.∣_∣₂
      (cong (suspMap 24) (suspend-composite-at 22 23 f (η 20))
        ∙ suspend-composite-at 23 24 (suspMap 22 f) (η 21))

v : fst A₇
v = fst η₇ σ′μ

H₇ : GroupHom A₇ Eleven
H₇ = New.value

abstract
  period : Period 2 A₇ v
  period = Right.twice (S₊∙ 7) 20 σ′μ

  killed : isInKer E² v
  killed = commute σ′μ ∙ cong (fst η₉) by-nine ∙ pres1 (snd η₉)

  read : fst H₇ v ≡ μη²
  read = T.rec (S.squash₂ _ _) (λ c →
    cong (λ f → fst f v) (New.computes c)
    ∙ J.Right.natural 22 21 (η 19) (James.On.h c) σ′μ
    ∙ cong (fst η₁₃) (sym (cong (λ f → fst f σ′μ) (Old.computes c)) ∙ mark ∙ Ten.Stable.residue-three 1)
    ∙ next) (fst (SelectedJamesPairs.At.connected 4))

  upper : Killed 504 Eleven
  upper = ElevenExponent.period
