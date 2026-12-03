{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayLeadingCycles where

-- A drop of at least two May weights in the literal cobar boundary
-- constructs the actual E₂ leading cycle. When its class vanishes,
-- an actual lower representative exists with exactly the same boundary.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.Algebra.Group.Properties as Group
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as Diff
import HopfInvariantOne.Algebra.MayBigradedSlices as Slice
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MayFilteredCancellation as Cancel
import HopfInvariantOne.Algebra.MilnorBigraded as BG

module Construction (d p n : ℕ) where
  private
    t = suc p
    k = suc t
    u = suc n
    v = suc u
    w = suc v
    module F = May.InDegree.Filtration d
    module A = May.InDegree.Associated d
    module D = Diff.InDegree d
    module Q = E₂.InDegree.Page d t n
    module N = AbGroupStr (BG.N d v .snd)
    module M = AbGroupStr (BG.N d w .snd)

  module From (x : F.Filtered k v .fst) (db : F.Filtered p w .fst)
    (drops : BG.d d v .fst (x .fst) ≡ db .fst) where
    private
      top = A.Quotient.class k v x
      mid = A.lowerInclusion t w .fst db
      mid-path : F.d k v .fst x ≡ A.lowerInclusion k w .fst mid
      mid-path = kerGroup≡ (F.discard k w) drops
      d₀-zero : A.d k v .fst top ≡ A.Quotient.Qg.0g k w
      d₀-zero = A.d-on-class k v x
        ∙ A.Quotient.image→class-zero k w (F.d k v .fst x) PT.∣ mid , sym mid-path ∣₁
    first : A.Cohomology.Cycles k u .fst
    first = top , d₀-zero

    private
      remainder = D.AtWeight.remainder t
      before = A.Quotient.class t v (remainder v .fst x)
      remainder-inclusion : (a : F.Filtered t w .fst) → remainder w .fst (A.lowerInclusion k w .fst a) ≡ a
      remainder-inclusion a = Slice.Positive.stage-ext d t w
        (Slice.Positive.Q.F.Level.fixed d t w t (F.asFiltered t w .fst a))
      rem-drop : A.Quotient.class t w (remainder w .fst (F.d k v .fst x)) ≡ A.Quotient.Qg.0g t w
      rem-drop = A.Quotient.image→class-zero t w (remainder w .fst (F.d k v .fst x)) PT.∣ db ,
        sym (cong (remainder w .fst) mid-path ∙ remainder-inclusion mid) ∣₁
      step-boundary : D.step t v .fst top ≡ A.d t v .fst before
      step-boundary = cong (A.Quotient.class t w) (D.AtWeight.connecting-after-quotient t v x)
        ∙ IsGroupHom.pres· (A.Quotient.classHom t w .snd) _ _
        ∙ cong₂ (A.Quotient.Qg._+_ t w) rem-drop (sym (A.d-on-class t v (remainder v .fst x)))
        ∙ A.Quotient.Qg.+IdL t w _

    second : Q.Cycles .fst
    second = A.Cohomology.class k u first , A.Cohomology.image→class-zero t v
      (D.Induced.onCycles t u first) PT.∣ before , A.Cohomology.cycle≡ t v (sym step-boundary) ∣₁

    cancel : Q.class second ≡ Q.Hg.0g → Cancel.Construction.Corrected d t n x
    cancel = Cancel.Construction.eliminate d t n x first refl second refl

    private
      da = BG.d d v
      subtract-boundary : (a : BG.N d v .fst) (b : BG.N d u .fst)
        → da .fst (a N.- BG.d d u .fst b) ≡ da .fst a
      subtract-boundary a b = IsGroupHom.pres· (da .snd) a (N.- BG.d d u .fst b)
        ∙ cong (M._+_ (da .fst a)) (IsGroupHom.presinv (da .snd) (BG.d d u .fst b)
          ∙ cong M.-_ (BG.d-squared d u b) ∙ Group.GroupTheory.inv1g (AbGroup→Group (BG.N d w)))
        ∙ M.+IdR (da .fst a)

    same-boundary : Q.class second ≡ Q.Hg.0g
      → PT.∥ Σ[ y ∈ F.Filtered t v .fst ] (BG.d d v .fst (y .fst) ≡ db .fst) ∥₁
    same-boundary equal = PT.map (λ { (a , b , y , corr) → y ,
      (cong (da .fst) corr ∙ subtract-boundary (x .fst N.- BG.d d u .fst (a .fst)) (b .fst)
        ∙ subtract-boundary (x .fst) (a .fst) ∙ drops) }) (cancel equal)
