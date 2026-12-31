{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenNinthLine where

-- The desuspended triple Whitehead product generates the
-- quotient modulo three. It also generates the ternary subgroup,
-- which is killed under double suspension.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms

private module EighteenNinthWitness where
  -- The kernel and cokernel of E₉ are killed by two, hence E₉
  -- identifies the subgroups killed by three. Desuspend the
  -- triple Whitehead product uniquely in this subgroup.
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer as P using (two)
  open import ThreeByThree using (Period)
  open import PeriodCharts using (along)
  open import EighteenNineBound as N using (X; E₉; B; c; d)
  import EighteenTenthWhitehead as W
  import NineLetterFibre as Nine
  import NineClassification
  import ScalarDivision

  module D = ScalarDivision.At X c 3
  module A = P.At c d E₉ 3
  private
    abstract
      kernel : (x : fst X) → isInKer E₉ x → Period 2 X x
      kernel x r = T.rec (S.squash₂ _ _) (λ { (v , t) → subst (Period 2 X) t (N.two v) }) (N.kernel x r)

      cover : (y : fst B) → isInIm E₉ (pos 2 ℤ[ B ]· y)
      cover y = T.rec2 T.squash₁ (λ { (h , p) e → N.With.J.Exact.exact h p _
        (homPresℤ· (N.With.H h p) y (pos 2) ∙ along 2 e N.cube _) })
        Nine.extension (NineClassification.classified 8)

    module U = A.Kernel 2 (two 1) kernel
    module V = U.Cover 2 (two 1) cover

  transfer = V.equivalence
  axis : fst A.X.group
  axis = invEq (fst transfer) (W.value , W.period)
  u = fst axis

  abstract
    suspends : fst E₉ u ≡ W.value
    suspends = cong fst (secEq (fst transfer) (W.value , W.period))

    indivisible : ¬ D.Has u
    indivisible h = W.not-divisible (T.map (λ { (v , t) → fst E₉ v ,
      sym (homPresℤ· E₉ v (pos 3)) ∙ cong (fst E₉) t ∙ suspends }) h)

open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import ChosenCharts using (C)
import Cubical.Relation.Nullary
open import PrimeTransfer using (Reduced)
open import OddSphereFiniteness using (module Odd)
open import EightLetterComparison using (extension)
open import EighteenNineBound using (X; E₉; c)
open EighteenNinthWitness using (module A; transfer; axis; u; suspends; indivisible)
open import EighteenNinthImage using (Test; E²)
open import EighteenEighthImage using (module Here)
import EighteenNinthCubic
import EighteenTenthWhitehead as W
import PrimaryLineReduction
import CyclicPrimaryImage

module P = PrimaryLineReduction.At {X} c 3 u (snd axis)

abstract
  generate : (x : fst X) → Cubical.Relation.Nullary.¬ (EighteenNinthCubic.Div.Has x)
    → EighteenNinthCubic.Spans x
  generate x p y = T.rec T.squash₁ (λ { (h , a) →
    EighteenNinthCubic.At.generate h a Here.eighth x p y }) extension

  span : P.Span
  span = generate u indivisible

  reduced : Reduced 3 X
  reduced = P.reduced (Odd.generated 3 17) span

  image : Test
  image = P.image (π'-comm 27 {A = S₊∙ 11}) E² span (cong (fst W.E) suspends ∙ W.killed)

nine : GroupEquiv (C 3) A.X.group
nine = CyclicPrimaryImage.Three.chart X c u (snd axis)
  (λ t → W.nonzero (sym suspends ∙ cong (fst E₉) t ∙ IsGroupHom.pres1 (snd E₉)))
  (P.spans span reduced)

ten : GroupEquiv (C 3) A.Y.group
ten = compGroupEquiv nine transfer

abstract
  first : fst (fst (fst nine) fone) ≡ u
  first = GroupStr.·IdR (snd X) u

  second : fst (fst (fst ten) fone) ≡ W.value
  second = cong (fst E₉) first ∙ suspends
