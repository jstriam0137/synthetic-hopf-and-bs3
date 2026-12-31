{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFifthAtThree where

-- The two axes of π₂₁(S⁴)[3] force a single ternary coordinate
-- on π₂₃(S⁵). The secondary lift supplies its marked generator.

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import RelativeMultiple using (Killed)

private module FifthRimUpper where
  -- The two axes of the relative James fibre have distinct jobs.
  -- The first maps injectively at three to S⁴ and the second accounts
  -- for all nine-torsion on S⁵ after the cubic James comparison.
  open import Cubical.Foundations.Pointed
  import Cubical.Data.Sigma
  open import Cubical.Data.Int.Base using (pos)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import ThreeByThree using (send; Period)
  open import ChosenCharts using (C)
  open import SaturatedKernel using (Hits; DividesKernel)
  open import FifthCubicInvariant using (James; Agreement; exists)
  open import FifthCubicFibre using (Over)
  open import FifthCubicBridge using (module On)
  open import RimAxisConstraint using (F; W; G; p; p₀; module T₇)
  open import RimProductRealization using (Model; Comparison)
  open import RimProductAxes using (U; V; E; b)
  open import FifthCubicNineLift using (K; H; Z)
  open import FifthRimQuotient using (B; Axis; r; i; Spanning)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun)
  import RimSuspendedCorrection
  open RimSuspendedCorrection.Degree 18 using (E₄)
  import RimAxisConstraint
  import RimLocalizedAxes
  import FifthCubicNineLift
  import FifthRimQuotient

  module Given
    (δ : GroupHom K G)
    (exact : (x : fst K) → isInKer δ x → isInIm i x)
    (next : (z : fst G) → isInKer p z → isInIm δ z)
    (zero : (x : fst K) → isInKer p (fst δ x))
    (forty : (x : fst B) → Period 40 H (fst E₄ x))
    (correct : (v : Axis) (z : fst V) →
      T.∥ Σ[ u ∈ fst K ] (fst δ u ≡ pos 24 ℤ[ G ]· fst (π'∘∙Hom 20 v) z)
        Cubical.Data.Sigma.× isInIm E₄ (pos 2 ℤ[ H ]· fst r u) ∥₁)
    (eight : (v : S₊∙ 10 →∙ S₊∙ 4) (z : fst V) → Period 8 W (fst (π'∘∙Hom 20 v) z))
    (ev : GroupEquiv (C 504) V)
    (c : isConnected 8 (typ F)) (j : Model →∙ F) (cj : isConnectedFun 4 (fst j))
    (test : Comparison j) (previous : Killed 6 RimLocalizedAxes.D)
    (divide : DividesKernel 3 p₀) (onto : isSurjective E)
    (upper : Killed 24 U) (bound : Killed 24 W)
    (e : GroupEquiv (C 6) (π'Gr 22 (S₊∙ 13)))
    (e' : GroupEquiv (C 504) (π'Gr 23 (S₊∙ 13))) (bottom : Killed 4 Z)
    (line : GroupEquiv (C 3) T₇.group) (plane : Hits 9 3 (idGroupHom {G = W})) where
    module A = RimAxisConstraint.At c j cj test previous divide onto upper bound
      using (module Given; left; right; second)
    module Q = FifthRimQuotient.Given δ exact next forty correct eight ev using (module By)
    module R = Q.By (j ∘∙ b) using (module At; b; choose; projects)
    private
      abstract
        same : (z : fst V) → fst R.b z ≡ fst A.second z
        same = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (∘∙-assoc j b g)
        prime : (z : fst V) → Period 8 W (fst A.right z)
        prime z = subst (Period 8 W) (cong (fst p) (same z)) (R.projects z)

      module C₀ = A.Given prime using (exact; generate)
      module At (h : James) (a : Agreement h) (s : Over h) (t : On.Base h a s) where
        module L = FifthCubicNineLift.Given e e' bottom line plane A.left C₀.exact h a s t
          using (detects; lift)

        abstract
          cover : (x : fst H) → Period 9 H x →
            T.∥ Σ[ w ∈ fst K ] (fst r w ≡ x) Cubical.Data.Sigma.× isInIm R.b (fst δ w) ∥₁
          cover x per = T.map (λ { (w , k , t) → w , t , T.map (λ { (z , p) → z , same z ∙ p })
            (C₀.generate L.detects _ (send {n = 81} δ w k) (zero w)) }) (L.lift x per)

          result : T.∥ Spanning ∥₁
          result = T.map (λ { (y , q) → R.At.covers y q cover }) R.choose

    abstract
      upper-bound : T.∥ Spanning ∥₁
      upper-bound = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
        (λ { (s , t) → At.result h a s t }) (On.marked h a) }) exists

open import Cubical.HITs.SetTruncation using (squash₂)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import ThreeByThree using (Reflects)
open import MultipleLift using (Divides)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import UnstableClient using (quaternionic)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (along; both; period; times)
open import PrimeTransfer using (Reduced)
open import SaturatedKernel using (Hits)
open import RimProductAxes using (U)
open import RimAxisConstraint using (W)
open import FifthCubicNineLift using (H; Z)
open import FifthRimQuotient using (module Primary; Spanning)
open import FourteenSelected using (twenty-one-seven)
open import SeventeenFifthMarked using (twenty-two-five)
open import SeventeenThirdIntegral using (exponent)
open import EighteenRimEntrance using (eight; shift)
open import EighteenFourthCubic using (forty)
open import EighteenFifthWitness using (module Hi; module Lifted; module Axes)
import EighteenFifthWitness as Marked
import SevenTernaryMark as Seven
import SeventeenThirdTernaryMark as Three
import TernaryPairHits
import RimLocalizedProduct as Product
import RimLocalizedBound
import RimLocalizedKernel

import FifthRimQuotient
import TenthComplete
import ZetaDescent

abstract
  five : Killed 4 Z
  five = along 4 twenty-two-five (both {C 4} {C 2 ⊕ C 2} 4
    (period 3 1) (both {C 2} {C 2} 4 (period 1 2) (period 1 2)))

private
  module Pair = TernaryPairHits.At (π'-comm 19 {A = S₊∙ 7}) (π'-comm 18 {A = S₊∙ 3})
    (quaternionic 19) using (module Mark)

  abstract
    plane : Hits 9 3 (idGroupHom {G = W})
    plane = Pair.Mark.hits idGroupHom Seven.value Three.value Seven.period Three.three
      Seven.nonzero Three.nonzero T.∣ _ , refl ∣₁ T.∣ _ , refl ∣₁

    seven : Killed 24 U
    seven = along 24 twenty-one-seven (both {C 8 ⊕ C 4} {C 3} 24
      (both {C 8} {C 4} 24 (period 7 3) (period 3 6)) (period 2 8))

    four : Killed 24 W
    four = along 24 (quaternionic 19) (both {U} {π'Gr 19 (S₊∙ 3)} 24
      seven (times {π'Gr 19 (S₊∙ 3)} 2 12 exponent))

    upper : T.∥ Spanning ∥₁
    upper = T.rec T.squash₁ (λ { (j , c , t) → FifthRimUpper.Given.upper-bound
       Hi.δ Hi.exact Hi.exact-next Hi.zero forty (Lifted.correct shift) eight Axes.twenty-one-ten
       Product.connected j c t RimLocalizedBound.period-six RimLocalizedKernel.divide
       ZetaDescent.onto-ten seven four (TenthComplete.stable 1) (Axes.eleven 0) five Seven.chart plane })
       Product.exists

  module Result = FifthRimQuotient.Selected upper Marked.value Marked.period Marked.nonzero
    using (at-one; chart; reduced)

chart : GroupEquiv (C 3) Primary.group
chart = Result.chart

at-one : fst (fst (fst chart) (1 , tt)) ≡ Marked.value
at-one = Result.at-one

torsion : T.∥ GroupEquiv (C 3) Primary.group ∥₁
torsion = T.∣ chart ∣₁

reduced : Reduced 3 H
reduced = Result.reduced

abstract
  reflect : {B : Group₀} (f : GroupHom RimAxisConstraint.J B) → Divides 3 f → Reflects 3 f
  reflect f d x l k = T.rec (squash₂ _ _) (λ { (j , c , t) →
    RimAxisConstraint.At.reflect Product.connected j c t RimLocalizedBound.period-six
      RimLocalizedKernel.divide ZetaDescent.onto-ten seven four f d x l k }) Product.exists
