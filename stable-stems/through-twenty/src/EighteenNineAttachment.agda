{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenNineAttachment where

-- The boundary W₉∘(μη) is four times the σζ axis. Its order is
-- forced by the kernel count. Stabilization distinguishes it from
-- the two other nonzero involutions.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone; fzero; fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import ThreeByThree using (send; Period)
open import EighteenSevenEta using (stable; detected)
open import EighteenEightBound using (A₉)
open import EighteenOctonion using (ζ₁₅)
open import EighteenOctonionicCharts using (z; v; fourth; module Nine)
open import EighteenNineTenOrders using (P₉; module Tenth)
open import EighteenOrders using (nine-mono)
open import EighteenNineBound using (E₉; c)
open import KernelLabels using (widen)
import ProductInvolution
import NineKernel
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import EighteenNineStable as S

w = fst P₉ fone
private
  module A = GroupStr (snd A₉)
  module Image = ProductInvolution.At.Within 6 4 refl c 8 Nine.chart stable z v
    Nine.first Nine.second (S.fourth ζ₁₅) detected fourth

abstract
  twice : isInKer stable (pos 2 ℤ[ A₉ ]· z)
  twice = S.twice ζ₁₅

  nonzero : ¬ (w ≡ A.1g)
  nonzero e = fzero≠fone (sym (nine-mono fone e))

  order : Period 2 A₉ w
  order = send {n = 2} P₉ fone refl

  killed : isInKer E₉ w
  killed = NineKernel.James.Degree.killed 7 25 (fst Tenth.line fone)

  boundary : w ≡ pos 4 ℤ[ A₉ ]· z
  boundary = Image.identify w (widen A₉ 1 3 (2 , refl) w order) order (S.gone w killed) nonzero

  suspends : isInKer E₉ (pos 4 ℤ[ A₉ ]· z)
  suspends = cong (fst E₉) (sym boundary) ∙ killed
