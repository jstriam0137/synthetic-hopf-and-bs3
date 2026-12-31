{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenSeventhTernary where

-- The secondary class lost by double suspension in stem 18
-- detects the incoming cubic boundary from π₂₆(S¹⁹). The next
-- double suspension transfers the full ternary line.

import Cubical.HITs.PropositionalTruncation as T

private module NineteenSeventhRim where
  -- The S¹¹ rim detects every ternary class in the relative fibre
  -- in degree 24, and the next degree is binary. These two estimates
  -- control the first stage map on both sides of suspension.

  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)

  private module CoveredHeight where
    -- A bounded family covering a fixed multiple controls divisibility
    -- by p. Passing from p to higher powers requires no new cover.

    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; _·_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInIm)
    open import StemSeven.TorsionTransfer using (Inverse)
    open import ThreeByThree using (send; Period)
    open import PrimaryHeight using (Threshold; powers; cancel)
    open import RelativeMultiple using (Killed)

    abstract
      through : {A D : Group₀} (p m k : ℕ) → Inverse p m → Inverse p k →
        Killed (m · p) A → (j : GroupHom A D) →
        ((x : fst D) → isInIm j (pos k ℤ[ D ]· x)) → Threshold p p D
      through {A} {D} p m k u w bound j cover x t z e = cancel {D} p k w x t
        (cancel {D} p m u _ (powers D x p k ∙ cong (pos k ℤ[ D ]·_) t ∙ rUnitℤ· D (pos k))
          (cong (pos m ℤ[ D ]·_) (cong (pos k ℤ[ D ]·_) (sym e) ∙ powers D z k p)
            ∙ sym (multiply D (pos k ℤ[ D ]· z) m p)
            ∙ T.rec (GroupStr.is-set (snd D) _ _) (λ { (v , t) →
              cong (pos (m · p) ℤ[ D ]·_) (sym t) ∙ send {n = m · p} j v (bound v) }) (cover z)))

      square : {D : Group₀} (p q : ℕ) → Threshold p q D → Threshold (p · p) q D
      square {D} p q short x t z e = short x (short _ (sym (multiply D x p p) ∙ t)
        (pos p ℤ[ D ]· z) (powers D z q p ∙ cong (pos p ℤ[ D ]·_) e)) z e

  private module ScaledKernelTest where
    -- A projected generating family detects a p-torsion class,
    -- provided a Hopf homomorphism separates the projected generators
    -- from the suspensions. This handles both maps in the James sequence.

    open import Cubical.Foundations.Prelude
    open import Cubical.Data.Nat using (ℕ; _·_)
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm; isInKer)
    open import StemSeven.TorsionTransfer using (Inverse)
    open import PrimaryHeight using (cancel)
    open import ThreeByThree using (send; Period; Reflects)
    open IsGroupHom

    module At {D S R A J : Group₀}
      (r : GroupHom D R) (p : GroupHom R A) (H : GroupHom A D)
      (E : GroupHom S A) (i : GroupHom A J)
      (exact : (x : fst A) → isInKer i x → isInIm p x)
      (annihilate : (x : fst S) → isInKer H (fst E x))
      (q m k : ℕ) (u : Inverse q (m · k))
      (test : (x : fst D) → isInKer H (fst p (fst r x)) → Period m D x)
      (cover : (v : fst R) → isInIm r (pos k ℤ[ R ]· v)) where
      private
        module A = GroupStr (snd A)
        module R = GroupStr (snd R)
        module D = GroupStr (snd D)
        abstract
          read : (v : fst R) → isInKer H (fst p v) → Period (m · k) R v
          read v h = T.rec (R.is-set _ _) (λ { (x , e) →
            multiply R v m k ∙ cong (pos m ℤ[ R ]·_) (sym e) ∙ send {n = m} r x
              (test x (cong (fst H) (cong (fst p) e ∙ homPresℤ· p v (pos k))
                ∙ homPresℤ· H _ (pos k) ∙ cong (pos k ℤ[ D ]·_) h ∙ rUnitℤ· D (pos k))) })
            (cover v)

      abstract
        reflect : Reflects q p
        reflect x e h = cancel {R} q (m · k) u x e
          (read x (cong (fst H) h ∙ pres1 (snd H)))

        first : Reflects q E → (x : fst S) → Period q S x → isInKer i (fst E x) →
          x ≡ GroupStr.1g (snd S)
        first mono x t ker = mono x t (cancel {A} q (m · k) u _
          (send {n = q} E x t) (T.rec (A.is-set _ _) (λ { (v , e) →
            cong (pos (m · k) ℤ[ A ]·_) (sym e) ∙ send {n = m · k} p v
              (read v (cong (fst H) e ∙ annihilate x)) }) (exact _ ker)))

  open import Cubical.Foundations.Prelude hiding (lift; J)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation using (squash₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StemSeven.TorsionTransfer using (inverse)
  open import StemSeven.Cyclic120 using (module Chart)
  open import RelativeMultiple using (Killed)
  open import ChosenCharts using (C; K; P; _⊕_; module All)
  open import PeriodCharts using (period; along; both)
  open import ThreeByThree using (send; Period; Reflects)
  open import PrimaryHeight using (cancel; Threshold; powers)
  open import MultipleLift using (Divides)
  open import SixthRimProjection using (module M; module Column; module L)
  open import EighteenSixExact using (A₅; A₆; E₅)
  open import UnstableClient using (fifth-stem; twelve-five)
  open import EighthClassification using (fifteen-seven; eighth-stem)
  open import LowClassification using (thirteen-five)
  open import MarkedSeventh using (seventh-stem)
  open import FourteenSelected using (twenty-five-eleven)
  import EighteenSeventhAxes as Earlier
  import EighteenSixTernary
  import EighteenSixExact
  import EighteenFiveSixIntegral
  import EighteenFifthAtThree
  import SixthRimProjection as Rim
  import SixthRimPowers as Bounds
  import SixthHopfRange
  import SixJames
  import OddWordRange as W
  import RimProjection

  import BoundedThreshold

  import FibreLiftingSquare

  module Q = Column 22
  F = M.Q.fib
  J = π'Gr 23 M.stage
  entry = compGroupHom E₅ Q.j

  private
    module A = All RimProjection.complete

    abstract
      plane : Killed 2 K
      plane = both {C 2} {C 2} 2 (period 1 1) (period 1 1)

      cube : Killed 2 P
      cube = both {C 2} {K} 2 (period 1 1) plane

      lift : (x : fst Bounds.V) → isInIm Q.r (pos 8 ℤ[ Bounds.V ]· x)
      lift = Bounds.twenty-four (along 2 fifteen-seven cube)
        (Chart.period 29 _ twelve-five) (W.At.divides 6 2 15 tt (W.one (inverse 15 2 8 1 refl)))
        (along 2 (eighth-stem 7) plane)

      later : Killed 128 (π'Gr 24 F)
      later = Bounds.twenty-five
        (along 2 A.sixteen-seven (both {P} {C 2} 2 cube (period 1 1)))
        (Chart.period 1 _ thirteen-five) (along 2 (A.nine 6) cube)
        (along 16 twenty-five-eleven (both {C 16} {C 2} 16 (period 15 1) (period 1 8)))

      mono : Reflects 3 E₅
      mono x t a = cancel {A₅} 3 2 (inverse 3 2 2 1 refl) x t (EighteenSixTernary.kernel x a)

    module Given (h : SixJames.James) (s : SixJames.Agreement h) where
      module V = SixthHopfRange.On h s
      module P = Rim.On h (fifth-stem 0) V.twice 22
      abstract
        kernel : (x : fst Q.B) → isInKer P.H (fst Q.w x) → Period 4 Q.B x
        kernel x t = multiply Q.B x 2 2 ∙ P.kernel _ (Earlier.suspended x)
          (homPresℤ· P.p₂ x (pos 2) ∙ cong (pos 2 ℤ[ Q.B ]·_) t ∙ rUnitℤ· Q.B (pos 2))

      module Test = ScaledKernelTest.At Q.r Q.p P.H E₅ Q.j (M.Q.Ker-A→B⊂Im-fib→A 23)
        (EighteenSixExact.On.annihilate h s) 3 4 8 (inverse 3 32 2 21 refl) kernel lift

    abstract
      reflect : Reflects 3 Q.p
      reflect x t k = T.rec (squash₂ _ _) (λ { (h , s) → Given.Test.reflect h s x t k })
        SixJames.extension

      height : Threshold 3 3 (π'Gr 22 F)
      height x t z e = T.rec (squash₂ _ _) (λ { (f , a) →
        CoveredHeight.through 3 80 32 (inverse 3 80 2 53 refl) (inverse 3 32 2 21 refl)
          (Chart.period 239 _ (seventh-stem 7)) (π'∘∙Hom 22 f) a x t z e }) Earlier.axis

  abstract
    earlier : Reflects 3 entry
    earlier x t k = T.rec (squash₂ _ _) (λ { (h , s) → Given.Test.first h s mono x t k })
      SixJames.extension

    bottom : Divides 3 (M.Q.A→B 24)
    bottom = FibreLiftingSquare.At.square 3 23 M.bottom
      (λ x → T.∣ pos 43 ℤ[ π'Gr 24 F ]· x , powers (π'Gr 24 F) x 3 43
        ∙ snd (inverse 128 3 43 1 refl) (π'Gr 24 F) x (later x) ∣₁) reflect

    bound : Threshold 3 9 J
    bound = BoundedThreshold.Exact.bound Q.j (M.Q.B→fib 22)
      (M.Q.Ker-B→fib⊂Im-A→B 22) 3 8 3 3 (inverse 3 8 2 5 refl)
      (EighteenFiveSixIntegral.Given.six EighteenFifthAtThree.reduced)
      (CoveredHeight.square {π'Gr 22 F} 3 3 height)

open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import ThreeByThree using (Reflects)
open import ChosenCharts using (C)
open import RelativeMultiple using (Killed)
open import PeriodCharts using (period; along; both)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (module Along)
open import SeventhCubicInvariant using (James; Agreement; exists)
open import SeventhCubicFibre using (Over)
open import MarkedSeventh using (seventh-stem)
open import EighthClassification using (eighth-stem)
import SeventhCubicFibre as Bridge
import TorsionLifts
import JamesPrimeStep
module Rim = NineteenSeventhRim
import NineteenFifthTernary as Lower
import NineteenSixthTernary as Middle
import EighteenFifthWitness as Earlier
import EighteenFifthDouble

module A = JamesPrimeStep.At 4 22
E² = A.step
G = π'Gr 25 (S₊∙ 7)
comm = π'-comm 24 {A = S₊∙ 7}
module Primary = Torsion G comm 3

private
  abstract
    high : Divides 3 A.high
    high = By.compose 3 A.next (A.M.Q.A→B 24) Middle.square Rim.bottom

    two : Killed 2 (π'Gr 26 (S₊∙ 19))
    two = along 2 (eighth-stem 9) (both {C 2} {C 2} 2 (period 1 1) (period 1 1))

module On (h : James) (a : Agreement h) (s : Over h) (b : Bridge.On.Base h a s) where
  module B = Bridge.On.By h a s b
  module Q = A.Over 17 h
  module P = Q.ByMap B.j B.same
  private
    module Detect = P.Lost Earlier.value Earlier.period Earlier.nonzero
      (EighteenFifthDouble.kills Earlier.value Earlier.period) Rim.earlier 9 Rim.bound
      (TorsionLifts.nine P.bottom (B.J.divides-full 20 3 refl))

  abstract
    reflects : Reflects 3 Q.δ
    reflects = Detect.reflect 239 80 refl (inverse 3 80 2 53 refl) (seventh-stem 10)

    square : Divides 3 E²
    square = P.square 2 (inverse 2 3 1 1 refl) two reflects high (B.J.divides-full 21 2 refl)

abstract
  square : Divides 3 E²
  square u v p = T.rec T.squash₁ (λ { (h , a) → T.rec T.squash₁
    (λ { (s , b) → On.square h a s b u v p }) (Bridge.On.marked h a) }) exists

private module Transfer = Along 3 Lower.comm comm E² square Lower.reduced
open Transfer public using (equivalence; reduce) renaming (target to reduced)

chart : GroupEquiv (C 3) Primary.group
chart = compGroupEquiv Lower.chart equivalence

generator = fst E² Lower.generator

marked : fst (fst (fst chart) fone) ≡ generator
marked = refl

twenty-six-seven : GroupEquiv (C 3) Primary.group
twenty-six-seven = chart
