{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeCriterion where

-- A common two-cell comparison for stems 13 and 14.
-- The bottom inclusion only needs to kill one class to define
-- the fourfold bracket. We make the comparison at this class.
open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Morphisms using (isInKer; isInjective)
open import ThirteenCollapse public using (Cν; top; bottom; criterion)
import ThirteenCollapse as C
open import EpsilonObstruction using (Defined)
import KappaImage as K

abstract
  kappa : Defined ≡ isInKer bottom K.δ
  kappa = K.exact ∙ sym (C.S.exact K.δ)

  from-collapse : isInjective top → Defined
  from-collapse t = K.sufficient (transport (sym criterion) t)
