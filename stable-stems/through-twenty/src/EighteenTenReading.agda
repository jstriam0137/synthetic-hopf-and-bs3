{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenReading where

-- The two ambiguities in ⟨σ₁₀,12ν₁₇,σ₂₀⟩ have different
-- exponents at two. Precomposition by σ₂₁ factors through
-- the third suspension from S⁷. Postcomposition by σ₁₀ is
-- controlled by the fourth-order class E²(σζ).
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.Susp
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (along; both; period)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate; module Post)
open import SuspensionThrough using (split)
open import ZetaImage using (onto-five-ten)
open import ChosenCharts using (C; module All)
open import RimProjection using (complete)
open import DyadicScale using (doubles)
open import DyadicPowers using (dyadic)
open import EighteenBinaryBounds using (A; c)
open import EighteenNineBound using (E₉)
open import EighteenNineImage as Image using (a; b)
open import EighteenOctonionicCharts using (doubling; z; module Seven)
open import EighteenOctonion using (generator; ζ₁₅)
open import EighteenEightBound using (U; module U₈)
open import EighteenTenPeriod using (B; p)
open import EighteenTenBinary using (pair)
import IndexedSuspensions as I
import RightSuspension
import StemSeven.EtaPre as Pre
import CyclicLongReading
import CyclicAxes
import HopfWitnesses as W
open IsGroupHom

L = π'Gr 20 (S₊∙ 10)
R = π'Gr 27 (S₊∙ 17)
f = σ 1
h = σ 11
scale = Torsion.scale B (c 10) 63
post = π'∘∙Hom 27 f
pre = Pre.With.At.by h (S₊∙ 10)
private
  e = compGroupEquiv (Stem.step 11 2) (Stem.step 11 3)
  E³ = iterate 24 6 3
  i : GroupHom Seven.A.group (A 7)
  i = fst , makeIsGroupHom (λ _ _ → refl)
  project = compGroupHom i (compGroupHom E³ p)
  module M = CyclicAxes.With 6 0 Seven.chart using (module Map; j; left; right)
  module Axes = M.Map project using (second)

  abstract
    actual : a ≡ fst post (fst (fst e) ζ₁₅)
    actual = Post.natural 25 14 7 W.σ 2 ζ₁₅

    first : isInKer project M.left
    first = cong (fst p) (cong (fst E³) Seven.first ∙ cong (fst E₉) (sym doubling)
      ∙ homPresℤ· E₉ z (pos 2)) ∙ sym (multiply B a 2 2) ∙ Image.order

    second : isInKer project M.right
    second = cong (fst p) (cong (fst E³) Seven.second) ∙ pair

    killed : (x : fst (A 7)) → Period 8 (A 7) x → Period 2 B (fst E³ x)
    killed x t = Axes.second first second (x , t) ∙ rUnitℤ· B (pos (M.j (x , t)))

  module Line = CyclicLongReading.At e U₈.line U₈.cover (Chart.period 503 U (All.eleven complete 2))
    (compGroupHom post p) (cong (λ u → fst p (fst p u)) (sym actual) ∙ sym (multiply B a 2 2) ∙ Image.order)
    using (involutive)

  Z = π'Gr 17 (S₊∙ 7)
  up = iterate 17 6 3
  module J = RightSuspension.Along 16 23 6 (σ 8) using (by; natural)
  abstract
    down : isSurjective up
    down x = T.map (λ { (v , t) → fst (iterate 15 4 2) v ,
      sym (I.Classes.unpack 20 9 (fst (iterate 15 4 5) v)
        (fst up (fst (iterate 15 4 2) v)) (split 15 4 2 3 v)) ∙ t }) (onto-five-ten x)

    small : (v : fst Z) → Period 504 Z v
    small = along 504 (All.eighteen-seven complete)
      (both {C 2} {C 504} 504 (period 1 252) (period 503 1))

    two : (x : fst L) → Period 2 B (fst scale (fst pre x))
    two x = T.rec (ST.squash₂ _ _) (λ { (v , q) →
      let y = pos 63 ℤ[ Z ]· v
          t = send {n = 8} J.by y (sym (multiply Z v 8 63) ∙ small v)
      in cong (fst p) (sym (J.natural 3 y ∙ cong (fst pre) (homPresℤ· up v (pos 63)
        ∙ cong (pos 63 ℤ[ L ]·_) q) ∙ homPresℤ· pre x (pos 63))) ∙ killed (fst J.by y) t }) (down x)

abstract
  before : (x : fst L) → isInKer scale
    (ST.map (_∘∙ Cubical.HITs.Susp.suspFun∙ (fst h)) (dyadic L 1 x))
  before x = cong (fst scale)
    (cong (λ u → ST.map (_∘∙ u) (dyadic L 1 x)) (Pre.With.to-normal h)
      ∙ cong (fst pre) (doubles L 1 x) ∙ homPresℤ· pre x (pos 2))
    ∙ homPresℤ· scale (fst pre x) (pos 2) ∙ two x

  after : (x : fst R) → isInKer scale (fst post (dyadic R 2 x))
  after x = cong (fst scale) (cong (fst post) (doubles R 2 x) ∙ homPresℤ· post x (pos 4)
    ∙ multiply B (fst post x) 2 2) ∙ homPresℤ· scale (fst p (fst post x)) (pos 2)
    ∙ Line.involutive x
