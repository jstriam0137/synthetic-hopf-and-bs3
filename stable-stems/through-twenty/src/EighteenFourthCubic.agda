{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFourthCubic where

-- The first coordinate of the quaternionic splitting suspends to ν.
-- Multiplying this composite by 16 replaces ν by α₁. Only the
-- 3-primary subgroup of π₂₂(S⁷) is needed in the resulting test.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import RelativeMultiple using (Killed)

private module FourthCubicImage where
  -- The first coordinate of the quaternionic splitting suspends to ν.
  -- Multiplying this composite by 16 replaces ν by α₁. Only the
  -- 3-primary subgroup of π₂₂(S⁷) is needed in the resulting test.
  open import Cubical.Foundations.HLevels using (isSetΠ)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π'; π'-comm)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import ChosenCharts using (_⊕_)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import StemSeven.TorsionTransfer using (inverse; module Torsion)
  open import PrimaryHeight using (cancel)
  open import ThreeByThree using (send; Period)
  import ScalarDivision
  import StemSeven.EtaPre as Pre
  open IsGroupHom

  G = π'Gr 20 (S₊∙ 3)
  A = π'Gr 21 (S₊∙ 7)
  U = π'Gr 21 (S₊∙ 4)
  H = π'Gr 22 (S₊∙ 5)
  Z = π'Gr 22 (S₊∙ 8)
  module V = GroupStr (snd U)
  module D = ScalarDivision.At H (π'-comm 21 {A = S₊∙ 5}) 3 using (Has; P; combine; drop)
  E₃ = suspMapπ'Hom {A = S₊∙ 3} 20
  E₄ = suspMapπ'Hom {A = S₊∙ 4} 21
  E₇ = suspMapπ'Hom {A = S₊∙ 7} 21

  module At (q : S₊∙ 7 →∙ S₊∙ 4) (e : GroupEquiv (A ⊕ G) U)
    (coordinate : (x : fst A) (y : fst G) →
      fst (fst e) (x , y) ≡ fst (π'∘∙Hom 21 q) x V.· fst E₃ y)
    (bound : Killed 120 A)
    (low : (y : fst G) → D.Has (fst E₄ (fst E₃ y)))
    (α : S₊∙ 8 →∙ S₊∙ 5)
    (mark : S.∣ α ∣₂ ≡ pos 16 ℤ[ π'Gr 7 (S₊∙ 5) ]· S.∣ suspMap 6 q ∣₂)
    (null : (u : fst Z) → Period 3 Z u → isInKer (π'∘∙Hom 22 α) u) where
    private
      h = compGroupHom E₇ (π'∘∙Hom 22 (suspMap 6 q))

      abstract
        post : (x : fst A) → fst E₄ (fst (π'∘∙Hom 21 q) x) ≡ fst h x
        post = S.elim (λ _ → S.isSetPathImplicit) λ g → cong S.∣_∣₂ (suspend-composite-at 6 21 q g)

        kills : (x : fst A) → Period 3 A x → Period 16 H (fst h x)
        kills = S.elim (λ _ → isSetΠ λ _ → S.isSetPathImplicit) λ g t →
          let p = Pre.With.At.by g (S₊∙ 5) in
          sym (homPresℤ· p S.∣ suspMap 6 q ∣₂ (pos 16)) ∙ cong (fst p) (sym mark)
            ∙ null _ (send {n = 3} E₇ S.∣ g ∣₂ t)

        top : (x : fst A) → D.Has (fst E₄ (fst (π'∘∙Hom 21 q) x))
        top x = subst D.Has (sym (post x)) (D.drop 40 1 13 refl _
          (subst D.Has (homPresℤ· h x (pos 40))
            (D.drop 16 1 5 refl _ T.∣ 1π' 23 , pres1 (snd D.P)
              ∙ sym (kills _ (sym (multiply A x 3 40) ∙ bound x)) ∣₁)))

    abstract
      divide : (u : fst U) → D.Has (fst E₄ u)
      divide u = subst D.Has (sym (pres· (snd E₄) (fst (π'∘∙Hom 21 q) x) (fst E₃ y))
        ∙ cong (fst E₄) (sym (coordinate x y) ∙ secEq (fst e) u)) (D.combine _ _ (top x) (low y))
        where
        x : fst A
        x = fst (invEq (fst e) u)
        y : fst G
        y = snd (invEq (fst e) u)

      forty : ((y : fst G) → Period 40 H (fst E₄ (fst E₃ y))) →
        (u : fst U) → Period 40 H (fst E₄ u)
      forty lower-axis u = cong (pos 40 ℤ[ H ]·_) (cong (fst E₄)
          (sym (secEq (fst e) u) ∙ coordinate x y) ∙ pres· (snd E₄) _ _)
        ∙ pres· (snd scale) _ _ ∙ cong₂ Y._·_
          (cong (fst scale) (post x) ∙ sym (homPresℤ· h x (pos 40))
            ∙ cancel {H} 3 16 (inverse 3 16 1 5 refl) _ (send {n = 3} h _ t) (kills _ t))
          (lower-axis y)
        ∙ Y.·IdR _
        where
        module Y = GroupStr (snd H)
        x : fst A
        x = fst (invEq (fst e) u)
        y : fst G
        y = snd (invEq (fst e) u)
        scale : Cubical.Algebra.Group.Morphisms.GroupHom H H
        scale = Torsion.scale H (π'-comm 21 {A = S₊∙ 5}) 40
        t : Period 3 A (pos 40 ℤ[ A ]· x)
        t = sym (multiply A x 3 40) ∙ bound x

open import StemSeven.FourthStem using (q)
open import UnstableClient using (quaternionic)
open import ChosenCharts using (C; _⊕_)
open import SplitKernel using (Klein)
open import PeriodCharts using (along; both; period)
open FourthCubicImage using (module At; module D; A; G; H; U; E₃; E₄)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import ThirdSquare using (Good; exists)
open import Cubical.Homotopy.Group.Base using (1π')
open IsGroupHom
import BetaOne as B
import FifteenMiddle
import EighteenThirdTernary as Ternary
import EighteenThirdIntegral
import EighteenThirdBottom
import AlphaFourBracket
import TorsionLifts
import ThirdCubicProductMap
import EighteenAlphaProducts

private
  abstract
    short : Killed 120 A
    short y = T.rec (S.squash₂ _ _) (λ c → along 120 c
      (both {Klein} {_} 120 plane
        (both {C 8 ⊕ C 2} {C 3 ⊕ C 5} 120
          (both {C 8} {C 2} 120 (period 7 15) bit)
          (both {C 3} {C 5} 120 (period 2 40) (period 4 24)))) y)
      FifteenMiddle.twenty-two-seven
      where
      bit : Killed 120 (C 2)
      bit = period 1 60
      plane : Killed 120 Klein
      plane = both {C 2} {C 2} 120 bit bit

  E² = compGroupHom E₃ E₄
  module With (a : Good) where
    module L = EighteenThirdBottom.Bottom a using (prime; zero)
    module P = AlphaFourBracket.Given (Good.a a) using (g)

    abstract
      vanishes : (y : fst G) → Period 3 G y → isInKer E² y
      vanishes y e = T.rec (S.squash₂ _ _) (λ { (v , t , p) →
        cong (fst E²) (sym p) ∙ L.zero v t })
        (TorsionLifts.lift (ThirdCubicProductMap.Degree.read 16 S.∣ P.g ∣₂) 3 (Ternary.square-for S.∣ P.g ∣₂ L.prime) y e)

  abstract
    small : (y : fst G) → Period 40 H (fst E² y)
    small y = multiply H (fst E² y) 10 4
      ∙ cong (pos 10 ℤ[ H ]·_) (sym (homPresℤ· E² y (pos 4)) ∙ T.rec (S.squash₂ _ _)
        (λ c → With.vanishes c _ (sym (multiply G y 3 4) ∙ EighteenThirdIntegral.exponent y)) exists)
      ∙ rUnitℤ· H (pos 10)

    low : (y : fst G) → D.Has (fst E² y)
    low y = D.drop 40 1 13 refl _ T.∣ 1π' 23 , pres1 (snd D.P) ∙ sym (small y) ∣₁

  module Upper = At q (quaternionic 20) (λ _ _ → refl) short low
    (B.α₁ 0) (B.α₁-class 0) EighteenAlphaProducts.left-product using (divide; forty)

abstract
  divide : (x : fst U) → D.Has (fst E₄ x)
  divide = Upper.divide

  forty : (x : fst U) → Period 40 H (fst E₄ x)
  forty = Upper.forty small
