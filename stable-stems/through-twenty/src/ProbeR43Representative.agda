{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeR43Representative where

open import Cubical.Data.Unit using (tt)

-- Select a representative of every degree-60 class on Y together
-- with measurements on both projective spaces and a specified path
-- on the remaining axis. Keep the representative pointed, so it
-- has an actual contraction after pullback to the fibre.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙; _+ₕ∙_)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import PointwiseAdem using (E; add)
open import AdamsTerms using (H)
import R43FoldClasses as Classes

private module ProbeR43ProjectiveWords where
  -- Projective calibrations for all primary terms, including the
  -- integral coefficient and the extra Sq¹⁰ Sq³ of the residual.
  open IsGroupHom
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  import EMTrackMark as Marks
  import EMTrackSquares
  import EMTrackReindex
  import SuspendedEvenSection as Even
  import MarkedOddSquare

  open import Cubical.Data.Bool using (true)
  open import ProbeCalibratedBasis using (Y)
  open import ProbeCalibrationClasses using (Label; a₉; a₈₁; a₇₂; a₆₃; a₆₂₁; b₇; b₆₁; b₅₂; b₄₂₁; c₁)
  open import ProbeR43Symbols using (symbol)
  open import R43Fold using (scale)
  import R43ProjectiveEvaluation as Eval

  module On (X : Pointed₀)
      (s47 : Eval.even X 45) (g47 : Eval.gap X 46)
      (s51 : Eval.even X 49) (g51 : Eval.gap X 50)
      (s53 : Eval.even X 51) (g53 : Eval.gap X 52)
      (s55 : Eval.even X 53) (g55 : Eval.gap X 54)
      (s59 : Eval.even X 57) (g59 : Eval.gap X 58)
      (ψ : AbGroupHom (H X 59) Scalars) where
    module M = Marks.Over.AtTest 58 X ψ using (Null; fixed)
    module R = EMTrackReindex.On.AtMark 58 X ψ
    private
      module D47 = MarkedOddSquare.On 45 X s47 g47 using (module Along)
      module D51 = MarkedOddSquare.On 49 X s51 g51 using (module Along)
      module D53 = MarkedOddSquare.On 51 X s53 g53 using (module Along)
      module D55 = MarkedOddSquare.On 53 X s55 g55 using (module Along)
      module D59 = MarkedOddSquare.On 57 X s59 g59 using (module Along)
      module A₈ = EMTrackSquares.On.Along 50 8 X ψ using (pull; zero)
      module A₆ = EMTrackSquares.On.Along 52 6 X ψ using (pull; zero)
      module A₄ = EMTrackSquares.On.Along 54 4 X ψ using (pull; zero)
      module A₂ = EMTrackSquares.On.Along 50 2 X A₆.pull using (pull; zero)
      module B₂ = EMTrackSquares.On.Along 52 2 X A₄.pull using (pull; zero)
      module C₁₀ = EMTrackSquares.On.Along 48 10 X ψ using (pull; zero)

    abstract
      scaled : {f : typ X → E 60} → M.Null f → (i : Bool) → M.Null (λ x → scale 60 (f x) i)
      scaled m false = M.fixed λ _ → refl
      scaled m true = m

      integral : (f : typ X → E 55) → M.Null (λ x → Sq⁺ 55 5 (f x))
      integral = D55.Along.null 5 ψ tt

      axis : (f : typ X → E 47) → M.Null (λ x → Sq⁺ 50 10 (Sq⁺ 47 3 (f x)))
      axis f = C₁₀.zero (D47.Along.null 3 C₁₀.pull tt f)

    module AtInput (y : typ X → typ Y) where
      private
        a : typ X → E 51
        a x = fst (y x)
        b : typ X → E 53
        b x = fst (snd (y x))
        c : typ X → E 59
        c x = snd (snd (y x))
      abstract
        letter : (i : Label) → M.Null (λ x → fst (symbol i) (y x))
        letter a₉ = D51.Along.null 9 ψ tt a
        letter a₈₁ = A₈.zero (D51.Along.null 1 A₈.pull tt a)
        letter a₇₂ = D53.Along.null 7 ψ tt (λ x → Sq⁺ 51 2 (a x))
        letter a₆₃ = A₆.zero (D51.Along.null 3 A₆.pull tt a)
        letter a₆₂₁ = A₆.zero (A₂.zero (D51.Along.null 1 A₂.pull tt a))
        letter b₇ = D53.Along.null 7 ψ tt b
        letter b₆₁ = A₆.zero (D53.Along.null 1 A₆.pull tt b)
        letter b₅₂ = integral (λ x → Sq⁺ 53 2 (b x))
        letter b₄₂₁ = A₄.zero (B₂.zero (D53.Along.null 1 B₂.pull tt b))
        letter c₁ = D59.Along.null 1 ψ tt c

private module R43RepresentativeData where
  -- Carry two measurements and an evaluation on fromᵥ through
  -- data-valued induction on the admissible words.
  open IsGroupHom
  open import SuspendedProjectiveClass using (K)
  import EMTrackMark as Marks
  import EMTrackReindex
  open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ)
  open import ProbeCalibratedBasis using (Y)
  open import ProbeCalibrationClasses using (Label; word)
  open import ProbeR43Symbols using (symbol; represents)

  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import ProbeCalibrationAxes using (fromᵥ)
  import ProbeR43HighWords as High

  module Along (X Z : Pointed₀) (p : X →∙ Y) (u : Z →∙ Y)
      (α : AbGroupHom (H X 59) Scalars) (β : AbGroupHom (H Z 59) Scalars)
      (lp : (i : Label) → Marks.Over.AtTest.Null 58 X α (fst (symbol i ∘∙ p)))
      (lu : (i : Label) → Marks.Over.AtTest.Null 58 Z β (fst (symbol i ∘∙ u))) where
    module Left = Marks.Over.AtTest 58 X α using (Null; fixed)
    module Right = Marks.Over.AtTest 58 Z β using (Null; fixed)
    module L = EMTrackReindex.On.AtMark 58 X α using (add-null)
    module R = EMTrackReindex.On.AtMark 58 Z β using (add-null)
    Representative : fst (H Y 60) → Type
    Representative z = Σ[ f ∈ (Y →∙ K 60) ] (∣ f ∣₂ ≡ z) ×
      Left.Null (fst (f ∘∙ p)) × Right.Null (fst (f ∘∙ u)) ×
      ((v : E 51) → fst f (fst fromᵥ v) ≡ High.standard (fst High.pull z) v)

    module For {z : fst (H Y 60)} (s : Representative z) where
      rep = fst s
      reads = fst (snd s)
      left = fst (snd (snd s))
      right = fst (snd (snd (snd s)))
      high = snd (snd (snd (snd s)))
    open For public

    private
      abstract
        base : Representative (0ₕ∙ 60)
        base = const∙ _ _ , refl , (Left.fixed λ _ → refl) , (Right.fixed λ _ → refl) ,
          λ v → sym (cong (λ z → High.standard z v) (pres1 (snd High.pull)) ∙ High.neutral v)

        term : (i : Label) → Representative (word i)
        term i = symbol i , sym (represents i) , lp i , lu i , High.letter i

        sum : (x y : fst (H Y 60)) → Representative x → Representative y → Representative (x +ₕ∙ y)
        sum x y (f , a , l , r , h) (g , b , m , s , k) =
          ((λ z → add 60 (fst f z) (fst g z)) , (cong₂ (add 60) (snd f) (snd g) ∙ rUnitₖ 60 _)) ,
            (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl) ∙ cong₂ _+ₕ∙_ a b) ,
            L.add-null l m , R.add-null r s ,
            (λ v → cong₂ (add 60) (h v) (k v) ∙ High.sum (fst High.pull x) (fst High.pull y) v
              ∙ cong (λ z → High.standard z v) (sym (pres· (snd High.pull) x y)))

    abstract
      choose : (z : fst (H Y 60)) → Representative z
      choose = ProbeR43Symbols.For.all Representative base sum term

open IsGroupHom
import Cubical.HITs.SetTruncation as ST
open import TowerProbeBase using (B)
import SuspendedProjectiveIntegral as Section
import SuspendedEvenSection as Even
import EvenProjectiveSection

import ProbeR43Symbols

open import ProbeR43Letters using (q)
open import ProbeR43Projective using (U; ju; module AtP; module AtU)
open import ProbeComparisonEntries using (jp)
open import TowerProbe using (P)
private module Pr = ProbeR43ProjectiveWords using (module On)

module Left = Pr.On P
  (Even.Over.section B 2 43 (λ y → EvenProjectiveSection.pair 1 (ST.map fst y))) AtP.gap46
  (Even.Over.section B 6 43 (λ y → EvenProjectiveSection.pair 3 (ST.map fst y))) AtP.gap50
  (Even.Over.section B 8 43 (λ y → EvenProjectiveSection.pair 4 (ST.map fst y))) AtP.gap52
  (Even.Over.section B 10 43 (λ y → EvenProjectiveSection.pair 5 (ST.map fst y))) AtP.gap54
  (Even.Over.section B 14 43 (λ y → EvenProjectiveSection.pair 7 (ST.map fst y))) AtP.gap58
  AtP.ψ

module Right = Pr.On U
  (Even.Over.section B 6 39 (λ y → EvenProjectiveSection.pair 3 (ST.map fst y))) AtU.gap46
  (Even.Over.section B 10 39 (λ y → EvenProjectiveSection.pair 5 (ST.map fst y))) AtU.gap50
  (Even.Over.section B 12 39 (λ y → EvenProjectiveSection.pair 6 (ST.map fst y))) AtU.gap52
  (Even.Over.section B 14 39 (λ y → EvenProjectiveSection.pair 7 (ST.map fst y))) AtU.gap54
  (Even.Over.section B 18 39 (λ y → EvenProjectiveSection.pair 9 (ST.map fst y))) AtU.gap58
  AtU.ψ

p = q ∘∙ jp
u = q ∘∙ ju

module Main = R43RepresentativeData.Along P U p u AtP.ψ AtU.ψ
  (Left.AtInput.letter (fst p)) (Right.AtInput.letter (fst u))
  using (Representative; choose; high; left; reads; rep; right)
open Main public using (Representative; rep; reads; left; right; high; choose)
