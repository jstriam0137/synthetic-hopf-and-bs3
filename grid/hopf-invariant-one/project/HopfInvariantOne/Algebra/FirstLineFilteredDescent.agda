{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.FirstLineFilteredDescent where

-- For actual normalized one-cobar cycles, vanishing of the positive
-- first-line E₁ groups above weight one puts every cycle in F₁. This
-- uses the bounded original filtration, not a convergence assertion.
-- In cohomological degree one there are no nonzero incoming boundaries.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.MilnorBigraded as BG
import HopfInvariantOne.Algebra.MilnorGenerators as H
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedSlices as S
import HopfInvariantOne.Algebra.MayDegreeFiltrationBound as Bound
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayWeightZero as Zero

module Construction (d : ℕ) where
  private
    module F = May.InDegree.Filtration d
    module A = May.InDegree.Associated d
    module Z = BG.Cohomology d 0
    module Raw = AbGroupStr (Full.A 1 .snd)

  graded-d₀ : (p : ℕ) (x : A.Gr p 0 .fst) → A.d p 0 .fst x ≡ A.Quotient.Qg.0g p 1
  graded-d₀ p = SQ.elimProp (λ _ → A.Quotient.Qg.is-set p 1 _ _)
    (λ x → A.d-on-class p 0 x ∙ cong (A.Quotient.class p 1) (S.Positive.stage-ext d p 1 (H.d₀-zero (x .fst .fst .fst))))

  graded-cycle : (p : ℕ) (x : F.Filtered p 1 .fst)
    → BG.d d 1 .fst (x .fst) ≡ AbGroupStr.0g (BG.N d 2 .snd)
    → A.Cohomology.Cycles p 0 .fst
  graded-cycle p x closed = A.Quotient.class p 1 x ,
    (A.d-on-class p 1 x ∙ cong (A.Quotient.class p 2) (kerGroup≡ (F.discard p 2) closed))

  graded-boundaries-zero : (p : ℕ) (z : A.Cohomology.Cycles p 0 .fst)
    → A.Cohomology.class p 0 z ≡ A.Cohomology.Hg.0g p 0 → z .fst ≡ A.Quotient.Qg.0g p 1
  graded-boundaries-zero p z equal = PT.rec (A.Quotient.Qg.is-set p 1 _ _)
    (λ { (b , e) → sym (cong fst e) ∙ graded-d₀ p b }) (A.Cohomology.class-zero→image p 0 z equal)

  module Above (vanish : (p : ℕ) → isContr (A.FirstPagePositive (suc (suc p)) 0 .fst)) where
    private
      Eligible : BG.N d 1 .fst → Type₀
      Eligible x = F.discard 1 1 .fst x ≡ Raw.0g
      Closed : BG.N d 1 .fst → Type₀
      Closed x = BG.d d 1 .fst x ≡ AbGroupStr.0g (BG.N d 2 .snd)

    strip : (p : ℕ) (x : F.Filtered (suc p) 1 .fst) → Closed (x .fst) → Eligible (x .fst)
    strip zero x closed = x .snd
    strip (suc p) x closed = PT.rec (Raw.is-set _ _) descend
      (A.Quotient.class-zero→image (suc (suc p)) 1 x
        (graded-boundaries-zero (suc (suc p)) (graded-cycle (suc (suc p)) x closed)
          (isContr→isProp (vanish p) _ _)))
      where
      descend : Σ[ y ∈ F.Filtered (suc p) 1 .fst ] (A.lowerInclusion (suc (suc p)) 1 .fst y ≡ x) → Eligible (x .fst)
      descend (y , eq) = subst Eligible (cong fst eq)
        (strip p y (subst Closed (sym (cong fst eq)) closed))

    weight-at-most-one : (x : Z.Cycles .fst) → Eligible (x .fst)
    weight-at-most-one x = strip d (F.enlarge d (suc d) Cubical.Data.Nat.Order.≤-sucℕ 1 .fst
      (Bound.InDegree.entire d d ≤-refl 1 .fst (x .fst))) (x .snd)

    filtered-lift : AbGroupHom Z.Cycles (F.Filtered 1 1)
    filtered-lift .fst z = z .fst , weight-at-most-one z
    filtered-lift .snd = makeIsGroupHom λ x y → kerGroup≡ (F.discard 1 1) refl

    leading : AbGroupHom Z.Cycles (A.FirstPagePositive 1 0)
    leading = compGroupHom cycles (A.Cohomology.classHom 1 0)
      where
      cycles : AbGroupHom Z.Cycles (A.Cohomology.Cycles 1 0)
      cycles .fst z = graded-cycle 1 (filtered-lift .fst z) (z .snd)
      cycles .snd = makeIsGroupHom λ x y → A.Cohomology.cycle≡ 1 0
        (cong (A.Quotient.class 1 1) (IsGroupHom.pres· (filtered-lift .snd) x y))

    leading-injective : isInjective leading
    leading-injective x eq = PT.rec (Z.Zg.is-set _ _) make-zero
      (A.Quotient.class-zero→image 1 1 (filtered-lift .fst x)
        (graded-boundaries-zero 1 (graded-cycle 1 (filtered-lift .fst x) (x .snd)) eq))
      where
      make-zero : Σ[ y ∈ F.Filtered 0 1 .fst ] (A.lowerInclusion 1 1 .fst y ≡ filtered-lift .fst x)
        → x ≡ Z.Zg.0g
      make-zero (y , eq) = Z.cycle≡ (sym (cong fst eq)
        ∙ cong fst (Zero.InDegree.filtered-zero d 0 y))
