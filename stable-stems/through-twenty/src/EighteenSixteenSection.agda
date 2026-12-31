{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenSixteenSection where

-- Lift the stable binary summand one dimension lower. The Toda
-- generator changes sign under suspension, the η-product does not.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.ClassicalLow using (first)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ThreeByThree using (send; Period)
open import CyclicDyadic using (module Powers)
open import CyclicDyadicPair using (Independent)
open import DoubledCone using (module LevelAt)
open import SuspendedClasses using (normalize)
open import SuspensionComposition using (raise)
open import SuspendedEtaChain using (η₃)
open import EighteenUpperColumns using (A₁₆; A₁₇; E₁₆)
open import NuStarPrimary using (A; module P)
open import NuStarSuspension using (early)
open import NuStarPrecursor as Low using (σ₁₆; σ₂₃; ν₃₀)
open import NuStarUnstable as High using (σ₁₇; σ₂₄; ν₃₁)
import NuStarPrecursorPeriod as Order
import NuStarUnstableDetection as D
import EighteenBinary as B
import EighteenUpper
import EighteenEtaLift as E
import EighteenEtaReading as Eta
import SeventeenFiltrationLine as Line
import SeventeenRimColumns
import SeventeenUpperPassage as Passage
import SeventeenCritical as Critical
open import EighteenUpperSection using (module Base)
open import DyadicPowers using (natural)
open import NuStarSuspension using (late)
open import Cubical.Foundations.Equiv using (retEq)
import LiftDyadicPair
import TodaIndeterminacy
import TodaSuspension
import RightSuspension
import Cubical.HITs.Susp.Base
import Cubical.Algebra.Group.Properties
open IsGroupHom

c = π'-comm 32 {A = S₊∙ 16}
project = compGroupHom E₁₆ D.project

module Ingredients where
  module X = GroupStr (snd A₁₆)
  module Y = GroupStr (snd A₁₇)
  private module I = TodaIndeterminacy.Spheres σ₁₆ Low.a ν₃₀
  module J = TodaIndeterminacy.Spheres σ₁₇ High.a ν₃₁
  private module R = TodaSuspension.Between σ₁₆ Low.a ν₃₀
  S = suspMapπ'Hom {A = S₊∙ 23} 29
  module W = GroupStr (snd (Stem.G 7 15))
  a = Torsion.scale A₁₆ c 189
  b = Torsion.scale A₁₆ c 3
  by = compGroupHom a b

  abstract
    middle : ∣ Cubical.HITs.Susp.Base.suspFun∙ (fst Low.a) ∣₂ ≡ ∣ High.a ∣₂
    middle = cong ∣_∣₂ (normalize 29 Low.a)
      ∙ cong (fst S) (cong ∣_∣₂ (LevelAt.double 28 σ₂₃))
      ∙ pres· (snd S) ∣ σ₂₃ ∣₂ ∣ σ₂₃ ∣₂
      ∙ cong ∣_∣₂ (sym (LevelAt.double 29 σ₂₄))

    suspended : (x : fst A₁₆) → Low.InBracket x → High.InBracket (Y.inv (fst E₁₆ x))
    suspended x m = transport (sym (J.agree (Y.inv (fst E₁₆ x))))
      (R.member-at σ₁₇ High.a ν₃₁ (cong ∣_∣₂ (normalize 22 σ₁₆)) middle
        (cong ∣_∣₂ (normalize 32 ν₃₀)) x (transport (I.agree x) m))

    rises : (x : fst A₁₆) → fst E₁₆ (X.inv (fst by x)) ≡ D.value (Y.inv (fst E₁₆ x))
    rises x = presinv (snd E₁₆) (fst by x)
      ∙ cong Y.inv (homPresℤ· E₁₆ (fst a x) (pos 3)
        ∙ cong (pos 3 ℤ[ A₁₇ ]·_) (homPresℤ· E₁₆ x (pos 189)))
      ∙ sym (presinv (snd (compGroupHom (Torsion.scale A₁₇ D.c 189)
        (Torsion.scale A₁₇ D.c 3))) (fst E₁₆ x))

    eight : (x : fst A₁₆) → Low.InBracket x → Period 8 A₁₆ (X.inv (fst by x))
    eight x m = presinv (snd (Torsion.scale A₁₆ c 8)) (fst by x)
      ∙ cong X.inv (send {n = 8} b (fst a x) (Order.eight x m))
      ∙ Cubical.Algebra.Group.Properties.GroupTheory.inv1g A₁₆

    detects : (x : fst A₁₆) → Low.InBracket x →
      Independent A 2 0 (fst project (X.inv (fst by x))) Eta.axis
    detects x m = subst (λ u → Independent A 2 0 (fst D.project u) Eta.axis)
      (sym (rises x)) (D.pair (Y.inv (fst E₁₆ x)) (suspended x m))

  module N = RightSuspension.Along 31 32 15 (raise 3 2 29 η₃) using (by; natural)
  module C = Chart 1 (Stem.G 1 30) (first 30) using (period)

  abstract
    eta-two : (x : fst SeventeenRimColumns.A₁₆) → Period 2 A₁₆ (fst N.by x)
    eta-two = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      send {n = 2} (π'∘∙Hom 33 g) ∣ raise 3 2 30 η₃ ∣₂ (C.period _)

    step : (x : fst SeventeenRimColumns.A₁₆) →
      fst E₁₆ (fst N.by x) ≡ E.y (fst SeventeenRimColumns.E₁₆ x)
    step x = N.natural 1 x

  private module U = Passage.At Critical.double Critical.cancel using (module A)
  z = invEq (fst (Stem.stabilize 17 27)) Line.generator
  top = U.A.Split.lift z
  middle-lift = Passage.D.Split.lift (fst top)
  source = fst middle-lift
  v = fst SeventeenRimColumns.E₁₆ source

  abstract
    reads : E.f (fst E.to-stable v) ≡ Line.generator
    reads = cong E.f (cong (fst E.to-stable) (snd (snd middle-lift)) ∙ snd (snd top))
      ∙ secEq (fst (Stem.stabilize 17 27)) Line.generator

    product : fst D.rise (E.y v) ≡ Eta.product
    product = E.read v ∙ cong (fst E.mul) reads

  y = fst N.by source
  abstract
    q : fst project y ≡ Eta.axis
    q = cong (fst D.project) (step source) ∙ cong (fst P.binary) product

open Ingredients

Section = Σ[ f ∈ GroupHom A A₁₆ ]
  ((u : fst A) → fst early (fst E₁₆ (fst f u)) ≡ fst Base.put u)

module Pair (x : fst A₁₆) (eight₀ : Period 8 A₁₆ x)
    (pair : Independent A 2 0 (fst project x) Eta.axis) where
  private
    module L = LiftDyadicPair.Along 2 0 6 0 refl refl c B.comm project EighteenUpper.binary
      x y (sym (Powers.read A₁₆ 3 x) ∙ eight₀)
      (sym (Powers.read A₁₆ 1 y) ∙ eta-two source)
      (subst (λ z → Independent A 2 0 (fst project x) z) (sym q) pair) using (primary; right; section)
    f = L.section
    upper = compGroupHom E₁₆ D.rise
    abstract
      hit : (u : fst A) → fst upper (fst f u) ≡ fst P.put u
      hit u = sym (P.read (fst upper a₀) T.∣ 4 , sym (natural upper 4 a₀)
        ∙ cong (fst upper) (L.primary u) ∙ pres1 (snd upper) ∣₁)
        ∙ cong (fst P.put) (L.right u)
        where
        a₀ : fst A₁₆
        a₀ = fst f u

      down : (u : fst A) → fst early (fst E₁₆ (fst f u)) ≡ fst Base.put u
      down u = sym (retEq late (fst early (fst E₁₆ (fst f u)))) ∙ cong (invEq late) (hit u)
        ∙ retEq late (fst Base.put u)

  section : Section
  section = f , down

abstract
  exists : T.∥ Section ∥₁
  exists = T.map (λ { (x , m) → Pair.section (X.inv (fst by x)) (eight x m) (detects x m) }) Low.member
