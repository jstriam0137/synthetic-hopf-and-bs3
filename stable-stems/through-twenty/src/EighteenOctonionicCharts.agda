{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenOctonionicCharts where

-- Binary coordinates on the eighteenth diagonal from S⁷ through S⁹.
-- δζ and the surviving η-product form the two axes on S⁷.
-- Passing to S⁹ replaces δζ by a half of its double suspension.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Morphisms

private module CyclicKernelProjection where
  -- Let the involutions in ker f lie on an embedded cyclic line of
  -- order 2m. If the projection h of its generator has period m, then
  -- h vanishes on every such involution. Compare images under f without
  -- enumerating the line or choosing a sign for its generator.
  open import Cubical.Data.Nat using (ℕ; suc; _·_)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; idGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (Comm; module Torsion)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (Period; send)
  open import ChosenCharts using (C)
  open IsGroupHom

  module At {G H V : Group₀} (c : Comm G) (d : Comm H) (r m : ℕ) (n : 2 · m ≡ suc r)
    (f : GroupHom G V) (h : GroupHom G H) (l : GroupHom (C (suc r)) G)
    (mono : isInjective l)
    (cover : (x : fst G) → Period 2 G x → isInKer f x → isInIm l x) where
    private
      module A = Chart r (C (suc r)) idGroupEquiv
      module B = GroupStr (snd G)
      module D = GroupStr (snd H)
      module E = GroupStr (snd V)
      p = Torsion.scale G c 2
      k = compGroupHom l h
      q = compGroupHom k (Torsion.scale H d m)

    module Given (half : Period m H (fst k A.generator)) where
      private
        abstract
          all : (i : fst (C (suc r))) → Period m H (fst k i)
          all i = cong (fst q) (sym (A.generates i))
            ∙ homPresℤ· q A.generator (pos (fst i))
            ∙ cong (pos (fst i) ℤ[ H ]·_) half ∙ rUnitℤ· H _

          trivial : (i : fst (C (suc r))) → Period 2 G (fst l i) → isInKer h (fst l i)
          trivial i t =
            let a , u = A.divide 1 m n i (mono _ (homPresℤ· l i (pos 2) ∙ t)) in
            cong (fst k) (sym u) ∙ homPresℤ· k a (pos m) ∙ all a

      abstract
        vanishes : (x : fst G) → Period 2 G x → isInKer f x → isInKer h x
        vanishes x t z = T.rec (D.is-set _ _)
          (λ { (i , e) → cong (fst h) (sym e) ∙ trivial i (subst (Period 2 G) (sym e) t) })
          (cover x t z)

        compare : (x y : fst G) → Period 2 G x → Period 2 G y →
          isInKer h y → fst f x ≡ fst f y → isInKer h x
        compare x y a b v e =
          sym (D.·IdR _) ∙ cong (fst h x D.·_) (sym v) ∙ sym (pres· (snd h) x y)
            ∙ vanishes (x B.· y)
              (pres· (snd p) x y ∙ cong₂ B._·_ a b ∙ B.·IdR _)
              (pres· (snd f) x y ∙ cong (E._· fst f y) e
                ∙ cong (fst f y E.·_) (sym (E.·IdR _)) ∙ send {n = 2} f y b)

open import Cubical.Foundations.Equiv using (secEq; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin using (factorEquiv; fone; fzero)
open import Cubical.Data.Sigma using (≃-×)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquivDirProd; compGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
import StableStems.Range
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import BinarySaturation using (Part)
open import ChosenCharts using (C; _⊕_)
open import EighteenEightBound using (c₇; c₈; c₉; module U₈)
open import EighteenEightKernel using (line; mono; kernel)
open import EighteenOctonion using (ζ₁₄; ζ₁₅; generator; eight; large; module D)
open import EighteenSevenEta using (y; two; survives)
import OctonionicTransfer
open OctonionicTransfer.At 24
import EighteenLowerBounds as Bound

import BinaryPairChart as Pair
import TorsionProduct
import StemSeven.Signs as Signs
open IsGroupHom

σζ = fst put ζ₁₅
z = fst put₉ ζ₁₅
v = fst E² y
private
  module A = GroupStr (snd A₇)
  module B = GroupStr (snd A₈)
  module R = GroupStr (snd A₉)
  module H = GroupStr (snd U)
  module Axis = Signs.At U
  u = π'-comm 24 {A = S₊∙ 15}
  module Signed = Axis.Abelian u
  module K = CyclicKernelProjection.At c₈ u 7 4 refl E₈ trace line mono (kernel 1)

  abstract
    raised : fst step ζ₁₄ ≡ ζ₁₅
    raised = secEq (fst (StableStems.Range.Stem.step 11 1)) ζ₁₅

    first : Axis.Signed (pos 2 ℤ[ U ]· ζ₁₅) (fst trace (fst line fone))
    first = subst (λ w → Axis.Signed (pos 2 ℤ[ U ]· w) (fst trace (fst P w))) raised (signed ζ₁₄)

    half : Period 4 U (fst trace (fst line fone))
    half = Axis.zero (Axis.reverse (Signed.scale (pos 4) first))
      (sym (multiply U ζ₁₅ 4 2) ∙ U₈.member fone)

    long : Period 8 A₉ z
    long = send {n = 8} put₉ ζ₁₅ (U₈.member fone)

abstract
  doubling : pos 2 ℤ[ A₉ ]· z ≡ fst E² generator
  doubling = cong (pos 2 ℤ[ A₉ ]·_) (cong (fst put₉) (sym raised)) ∙ doubled ζ₁₄

  killed : isInKer E² (pos 4 ℤ[ A₇ ]· generator)
  killed = homPresℤ· E² generator (pos 4)
    ∙ cong (pos 4 ℤ[ A₉ ]·_) (sym doubling) ∙ sym (multiply A₉ z 4 2) ∙ long

private
  module Q = K.Given half
  t = pos 4 ℤ[ A₈ ]· σζ

  abstract
    visible : ¬ isInKer trace t
    visible p = snotz (D.detect 4 (U₈.injective _
      (homPresℤ· U₈.line fone (pos 4)
        ∙ cong (pos 4 ℤ[ U ]·_) (sym (head ζ₁₅))
        ∙ sym (homPresℤ· trace σζ (pos 4)) ∙ p)))

    order : Period 2 A₈ t
    order = sym (multiply A₈ σζ 2 4) ∙ send {n = 8} put ζ₁₅ (U₈.member fone)

    live : ¬ (y ≡ A.1g)
    live e₀ = survives (cong (fst E²) e₀ ∙ pres1 (snd E²))

    distinct : ¬ (pos 4 ℤ[ A₇ ]· generator ≡ y)
    distinct p = survives (cong (fst E²) (sym p) ∙ killed)

abstract
  fourth : ¬ Period 4 A₉ z
  fourth p = visible (Q.vanishes t order (homPresℤ· E₈ σζ (pos 4) ∙ p))

  independent : ¬ (pos 4 ℤ[ A₉ ]· z ≡ v)
  independent p = visible (Q.compare t (fst E₇ y) order (send {n = 2} E₇ y two)
    (off y) (homPresℤ· E₈ σζ (pos 4) ∙ p))

module Seven = Pair.EightTwo {A₇} c₇ Bound.seven generator y eight two large live distinct
module Nine = Pair.EightTwo {A₉} c₉ Bound.nine z v long (send {n = 2} E² y two)
  fourth survives independent

module Eight where
  private
    module Top = TorsionProduct.Line 8 u U₈.line U₈.injective U₈.member U₈.cover
    module Both = TorsionProduct.At 8 u c₇ c₈ e

  Model = C 8 ⊕ Pair.Model
  chart : GroupEquiv Model Both.Z.group
  chart = compGroupEquiv (GroupEquivDirProd Top.chart Seven.chart) Both.chart

  abstract
    exponent : (x : Part A₈) → Period 8 A₈ (fst x)
    exponent = Pair.Full.exponent {A₈} c₈ 3 128 Bound.eight
      (compEquiv (invEquiv (factorEquiv {8} {16}))
        (compEquiv (≃-× (idEquiv _) (invEquiv (factorEquiv {8} {2}))) (fst chart)))
