{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixteenSelectedCharts where

-- Chosen coordinates in the middle of the sixteenth diagonal.
-- E²π₂₁(S⁵) accounts for two of the four axes on S⁷. The other
-- two are Eζ′ and σ′μ₁₄. Octonionic splitting then adds the ninth
-- stable stem on S⁸.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_; _→∙_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom; π'; ·π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using
  (isSetGroupHom; compGroupEquiv; idGroupEquiv; GroupEquivDirProd)
open import SuspensionComposition using (iterate; raise; module Post)
open import BS3OctonionicProjection using (projection)
open import SevenLiftClass using (σ′)
import SevenEvenComposite as Double
open import ChosenCharts using (C; _⊕_; K; module All)
open import RimProjection using (complete)
open import SixteenSixExact using (A₅; A₆)
open import SixteenSixDouble using (E₆)
open import SixteenSixExponent using (A₇; Up)
open import SixteenEightChart using (A₈; P; Q)
open import SixteenFromFive using (exponent)
open import SixteenLowCharts using (twenty-one-five)
open import SixteenSelectedSection public using
  (twenty-two-six; ζ′; H₆; ζ₁₁; σ′η²σ; hopf; suspension; unique; dies; at-one; at-zero)
open import SixteenSevenAxis using (axis; point; Y)
open import JamesMuPoint using (m)
open import SevenFibreHopf using (H)
import SevenRestriction as R
import SixteenSelectedSection as F
import SixteenSevenAxis as Axis
import SixteenSevenExact as High
import SelectedJamesPairs
import ProjectedBinarySplit
import TenthComplete as Ten
import TenthChoices
import LiftChartSection
import NinthCharts
import OctonionicSplitting as Oct

private
  module James = SelectedJamesPairs.At.With 4 R.encode R.one R.u R.letter
  module Chosen = James.Value isSetGroupHom (λ h _ → H h 21)
  low = fst (LiftChartSection.recover complete)
  module Read = TenthChoices.AtSeven.With (fst low) (fst (snd low)) (snd (snd low))
  move = iterate 21 11 1
  μ₁₁ = fst (iterate 11 2 8) m

H₇ : GroupHom A₇ Y
H₇ = Chosen.value

σ′μ : fst A₇
σ′μ = axis μ₁₁

abstract
  mark : fst H₇ σ′μ ≡ point
  mark = T.rec (S.squash₂ _ _) (λ { (h , p , q) → cong (λ f → fst f σ′μ) q
    ∙ Axis.At.detection h p μ₁₁
    ∙ cong (fst move) (sym (Post.natural 11 2 1 HopfMap 10 m)
      ∙ cong (fst (iterate 11 1 10)) (cong (fst (π'∘∙Hom 11 HopfMap)) (NinthCharts.Charts.marked low))
      ∙ Read.stable)
    ∙ sym (Ten.Stable.residue-three 1) }) Chosen.possible

private
  abstract
    killed : (x : fst A₆) → isInKer H₇ (fst E₆ x)
    killed x = T.rec (S.squash₂ _ _) (λ { (h , p , q) → cong (λ f → fst f (fst E₆ x)) q
      ∙ High.At.killed h p x }) Chosen.possible

    exact : (x : fst A₇) → isInKer H₇ x → isInIm E₆ x
    exact x r = T.rec T.squash₁ (λ { (h , p , q) → High.At.exact h p x (exponent x)
      (sym (cong (λ f → fst f x) q) ∙ r) }) Chosen.possible

    zero : (k : fst (C 2 ⊕ A₅)) → isInKer H₇ (fst F.pair k)
    zero k = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (fst H₇) (sym t) ∙ killed v }) (F.lift k)

    cover : (x : fst A₇) → isInKer H₇ x → isInIm F.pair x
    cover x r = T.rec T.squash₁ (λ { (v , t) → subst (isInIm F.pair) t (F.image v) }) (exact x r)

  module U = ProjectedBinarySplit.At.With (π'-comm 21 {A = S₊∙ 7}) H₇
    (Ten.stable 1) σ′μ (exponent σ′μ) mark exponent F.pair F.monic zero cover
  change = GroupEquivDirProd {A = C 2} idGroupEquiv (GroupEquivDirProd {A = C 2} idGroupEquiv twenty-one-five)

twenty-three-seven : GroupEquiv Q A₇
twenty-three-seven = compGroupEquiv change U.chart

twenty-four-eight : GroupEquiv (P ⊕ Q) A₈
twenty-four-eight = compGroupEquiv (GroupEquivDirProd (All.nine complete 4) twenty-three-seven) (Oct.splitting 22)

private
  z : fst K
  z = (0 , tt) , (0 , tt)

abstract
  first : fst (fst twenty-three-seven) ((1 , tt) , (0 , tt) , z) ≡ σ′μ
  first = cong (λ x → fst (fst U.chart) ((1 , tt) , (0 , tt) , x))
    (IsGroupHom.pres1 (snd twenty-one-five)) ∙ U.at-one

  second : fst (fst twenty-three-seven) ((0 , tt) , (1 , tt) , z) ≡ σ′η²σ
  second = U.at-zero _ ∙ cong (λ x → fst F.pair ((1 , tt) , x))
    (IsGroupHom.pres1 (snd twenty-one-five)) ∙ F.upper

  raised : (a : fst K) → fst (fst twenty-three-seven) ((0 , tt) , (0 , tt) , a) ≡
    fst Up (fst (fst twenty-one-five) a)
  raised a = U.at-zero _ ∙ F.lower-axis _

  by-nine : isInKer Double.E² σ′μ
  by-nine = vanishes μ₁₁
    where
    kill : (g : S₊∙ 23 →∙ S₊∙ 14) (k : π' 14 (S₊∙ 7)) → isInKer Double.E² (S.map (_∘∙ g) k)
    kill g = S.elim (λ _ → S.isSetPathImplicit) λ k → Double.killed k g
    vanishes : (x : π' 20 (S₊∙ 11)) → isInKer Double.E² (axis x)
    vanishes = S.elim (λ _ → S.isSetPathImplicit) λ f → kill (raise 19 10 3 f) σ′

  octonionic : (a : fst P) (b : fst Q) → fst (fst twenty-four-eight) (a , b) ≡ ·π' 23
    (fst (π'∘∙Hom 23 projection) (fst (fst (All.nine complete 4)) a))
    (fst (suspMapπ'Hom {A = S₊∙ 7} 22) (fst (fst twenty-three-seven) b))
  octonionic a b = Oct.formula 22 _ _
