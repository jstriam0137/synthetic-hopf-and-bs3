{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.MilnorSeparatedPolynomialTests where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (Bool; _and_)
import Cubical.Data.FinData as F
import Cubical.Data.Vec as V
import Cubical.Data.List as L
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.CommRing.Polynomials.Typevariate.Base as Poly
import Cubical.Algebra.CommRing.Polynomials.Typevariate.UniversalProperty as UP
import HopfInvariantOne.Algebra.CubicPolynomial as CP
import HopfInvariantOne.Algebra.MilnorPolynomial as M
import HopfInvariantOne.Algebra.WordVariableBlockSeparation as Blocks
import HopfInvariantOne.Algebra.MilnorWordBlockSlots as Order
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.MilnorWordVariableNaturality as Lift
import HopfInvariantOne.Algebra.ProjectiveMilnorSchedulePolynomial as S
import HopfInvariantOne.Algebra.MilnorWordPolynomialScalars as Constants

into : F.Fin 2 → CommRingHom M.MilnorRing M.C²
into i = CP.substitution (λ h → M.Two.ξ i (suc h))
module Single (n : ℕ) where
  R = Vars.R n
  module W = S.At.W R (Vars.two-zero n) (Vars.Grade n) Vars.monomial using (wordValue; word-zero)
  value = W.wordValue (Order.clock n)
  test : CommRingHom M.MilnorRing R
  test = UP.inducedHom R (Constants.At.constant n) (λ j → value (suc j))

module At (p q : ℕ) where
  n = p + q
  module Slots = Blocks.At p q using (left; right; pairing; zeros; module Left; module Right)
  module Raw = Single n using (module W)
  module R = CommRingStr (Vars.R n .snd)
  outer = L.map Slots.right (Order.clock q)
  inner = L.map Slots.left (Order.clock p)
  words : F.Fin 2 → L.List (Vars.Grade n)
  words F.zero = outer
  words (F.suc F.zero) = inner
  module Tensor = M.SlotEvaluation (Vars.R n) (Constants.At.constant n) (F.Fin 2)
    (λ i → Raw.W.wordValue (words i)) (λ i → Raw.W.word-zero (words i))
  private
    module Inner = Lift.At Slots.left Slots.Left.hom Slots.Left.monomial
    module Outer = Lift.At Slots.right Slots.Right.hom Slots.Right.monomial
    module Agree (f g : CommRingHom M.MilnorRing (Vars.R n)) (const : ∀ b → f .fst (CP.Polynomial.const b) ≡ g .fst (CP.Polynomial.const b))
      (var : ∀ j → f .fst (M.Single.ξ (suc j)) ≡ g .fst (M.Single.ξ (suc j))) where
      all : ∀ a → f .fst a ≡ g .fst a
      all = UP.elimProp (R.is-set _ _) (var _) (const _) (λ {x} {y} ex ey → IsCommRingHom.pres+ (f .snd) x y ∙ cong₂ R._+_ ex ey ∙ sym (IsCommRingHom.pres+ (g .snd) x y))
        (λ {x} {y} ex ey → IsCommRingHom.pres· (f .snd) x y ∙ cong₂ R._·_ ex ey ∙ sym (IsCommRingHom.pres· (g .snd) x y))
  outer-value : ∀ a → Tensor.hom .fst (into F.zero .fst a) ≡ Slots.Right.hom .fst (Single.test q .fst a)
  outer-value = Agree.all (Tensor.hom ∘cr into F.zero) (Slots.Right.hom ∘cr Single.test q)
    (λ b → cong (λ v → DS.base v b) (sym (Slots.zeros p q))) (λ j → sym (Outer.word (Order.clock q) (suc j)))
  inner-value : ∀ a → Tensor.hom .fst (into F.one .fst a) ≡ Slots.Left.hom .fst (Single.test p .fst a)
  inner-value = Agree.all (Tensor.hom ∘cr into F.one) (Slots.Left.hom ∘cr Single.test p)
    (λ b → cong (λ v → DS.base v b) (sym (Slots.zeros p q))) (λ j → sym (Inner.word (Order.clock p) (suc j)))
  private module T = CommRingStr (M.C² .snd)
  separable : ∀ v u a b → Vars.At.coeff n (v V.++ u) .fst (Tensor.hom .fst (into F.zero .fst a T.· into F.one .fst b))
    ≡ Vars.At.coeff q u .fst (Single.test q .fst a) and Vars.At.coeff p v .fst (Single.test p .fst b)
  separable v u a b = cong (Vars.At.coeff n (v V.++ u) .fst) (IsCommRingHom.pres· (Tensor.hom .snd) _ _
    ∙ cong₂ R._·_ (outer-value a) (inner-value b) ∙ R.·Comm _ _)
    ∙ Slots.pairing v u (Single.test p .fst b) (Single.test q .fst a) ∙ Cubical.Data.Bool.and-comm _ _
