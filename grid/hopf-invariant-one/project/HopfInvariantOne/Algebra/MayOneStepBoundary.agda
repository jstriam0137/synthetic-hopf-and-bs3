{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayOneStepBoundary where

-- If an actual cycle in F_q is the differential of a primitive in
-- F_(q+1), its genuine leading E₂ class is zero. The primitive's
-- E₁ differential has the target as its representative modulo a
-- specific d₀ boundary computed by the filtered remainder.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.MayBigradedFirstDifferential as D
import HopfInvariantOne.Algebra.MayBigradedSecondPage as E₂
import HopfInvariantOne.Algebra.MayBigradedSlices as Slices
import HopfInvariantOne.Algebra.MilnorBigraded as BG

module Construction (d p n : ℕ) where
  private
    q = suc p
    k = suc q
    u = suc n
    v = suc u
    module F = May.InDegree.Filtration d
    module A = May.InDegree.Associated d
    module Diff = D.InDegree d
    module Q = E₂.InDegree.Page d p n
    module H = A.Cohomology q u

  module From (a : F.Filtered k u .fst) (z : F.Filtered q v .fst)
    (drops : BG.d d u .fst (a .fst) ≡ z .fst) where
    private
      top = A.Quotient.class k u a
      lowered : F.d k u .fst a ≡ A.lowerInclusion k v .fst z
      lowered = kerGroup≡ (F.discard k v) drops
      closed : A.d k u .fst top ≡ A.Quotient.Qg.0g k v
      closed = A.d-on-class k u a ∙ A.Quotient.image→class-zero k v (F.d k u .fst a) PT.∣ z , sym lowered ∣₁
    first : A.Cohomology.Cycles k n .fst
    first = top , closed
    private
      rem = Diff.AtWeight.remainder q
      before = A.Quotient.class q u (rem u .fst a)
      rem-z : rem v .fst (F.d k u .fst a) ≡ z
      rem-z = cong (rem v .fst) lowered ∙ Slices.Positive.stage-ext d q v
        (Slices.Positive.Q.F.Level.fixed d q v q (F.asFiltered q v .fst z))
      step : Diff.step q u .fst top ≡ A.Quotient.Qg._+_ q v (A.Quotient.class q v z) (A.d q u .fst before)
      step = cong (A.Quotient.class q v) (Diff.AtWeight.connecting-after-quotient q u a)
        ∙ IsGroupHom.pres· (A.Quotient.classHom q v .snd) _ _
        ∙ cong₂ (A.Quotient.Qg._+_ q v) (cong (A.Quotient.class q v) rem-z) (sym (A.d-on-class q u (rem u .fst a)))

    first-boundary : (b : H.Cycles .fst) → b .fst ≡ A.Quotient.class q v z
      → Diff.d₁ q n .fst (A.Cohomology.class k n first) ≡ H.class b
    first-boundary b represents = cong H.class (H.cycle≡ {x = Diff.Induced.onCycles q n first} {y = H.Zg._+_ b boundary}
      (step ∙ cong (λ t → A.Quotient.Qg._+_ q v t (A.d q u .fst before)) (sym represents)))
      ∙ IsGroupHom.pres· (H.classHom .snd) b boundary
      ∙ cong (H.Hg._+_ (H.class b)) (H.image→class-zero boundary PT.∣ before , refl ∣₁)
      ∙ H.Hg.+IdR (H.class b)
      where boundary = H.boundaryHom .fst before

    second-zero : (b : H.Cycles .fst) → b .fst ≡ A.Quotient.class q v z
      → (t : Q.Cycles .fst) → t .fst ≡ H.class b → Q.class t ≡ Q.Hg.0g
    second-zero b represents t leading = Q.image→class-zero t PT.∣ A.Cohomology.class k n first ,
      Q.cycle≡ {x = Q.boundaryHom .fst (A.Cohomology.class k n first)} {y = t} (first-boundary b represents ∙ sym leading) ∣₁
