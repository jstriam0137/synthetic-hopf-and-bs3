{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayRectangularReadings where

-- On the genuine degree-wise equivalence, the independent coefficient
-- maps on the normalized May quotient read the corresponding squarefree
-- word coefficients. They therefore detect equality on the whole quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.Bool.Properties using (isSetBool)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.AbGroup.Base
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.FiniteDirectSumCoordinates as Coord
import HopfInvariantOne.Algebra.ExteriorFiniteIndices as Finite
import HopfInvariantOne.Algebra.ExteriorBarDual as Dual
import HopfInvariantOne.Algebra.RectangularMilnorWords as Words
import HopfInvariantOne.Algebra.RectangularBidegreeIndices as Id
import HopfInvariantOne.Algebra.RectangularBarSupport as Support
import HopfInvariantOne.Algebra.MayRectangularCochains as Cochain
import HopfInvariantOne.Algebra.MayBigradedCoefficients as Coeff
import HopfInvariantOne.Algebra.SelectedCoordinates as Checked

module Construction (d p q : ℕ) where
  private
    k = suc p
    size = d · d
    Word = Support.Construction.Word d d q
    discrete = Finite.Construction.normal-discrete size q
    keep = Id.Construction.keep d k q
    Index = Id.Construction.WordIndex d k q
    enc = Id.Construction.encode d k q
    module K = Coord.Canonical Word discrete AC.Scalars

  coefficient : Index → AbGroupHom (Cochain.Construction.Gr d p q) AC.Scalars
  coefficient v = Coeff.InWeight.At.coefficient d p q (enc v)

  private
    on-basis : (i j : Index) → coefficient i .fst (Cochain.Construction.equivalence d p q .fst .fst
        (Id.Construction.Selected.toSubset d k q .fst (Id.Construction.Selected.Basis.basis d k q j .fst true)))
      ≡ Dual.Construction.At.coefficient size q (i .fst) (Dual.Construction.At.basis size q (j .fst) .fst true)
    on-basis i j = cong (coefficient i .fst) (Cochain.Construction.on-word d p q j) ∙ cases (discrete (i .fst) (j .fst))
      where
      cases : Dec (i .fst ≡ j .fst) →
        coefficient i .fst (Coeff.InWeight.At.B.monomial-class d p q (enc j))
          ≡ Dual.Construction.At.coefficient size q (i .fst) (Dual.Construction.At.basis size q (j .fst) .fst true)
      cases (yes same) = cong (λ z → coefficient i .fst (Coeff.InWeight.At.B.monomial-class d p q (enc z)))
          (sym (Σ≡Prop (λ z → isSetBool (keep z) Cubical.Data.Bool.Base.true) {u = i} {v = j} same)) ∙ Coeff.InWeight.At.diagonal d p q (enc i)
        ∙ sym (K.basis-diagonal (i .fst) true)
        ∙ cong (λ z → Dual.Construction.At.coefficient size q (i .fst) (Dual.Construction.At.basis size q z .fst true)) same
      cases (no different) = Coeff.InWeight.At.off-diagonal d p q (enc i) (enc j)
          (λ eq → different (Words.Construction.At.encode-injective d d q (i .fst) (j .fst) (cong fst eq)))
        ∙ sym (K.basis-off-diagonal (j .fst) (i .fst) (λ s → different (sym s)) true)

    module Argument = Checked.Construction.Comparison Word discrete (Finite.Construction.normal-finite size q) keep
      (Cochain.Construction.Gr d p q) (Cochain.Construction.equivalence d p q) coefficient on-basis

  reads : (v : Index) (x : Cochain.Construction.Bar d p q .fst)
    → coefficient v .fst (Cochain.Construction.equivalence d p q .fst .fst x)
      ≡ Dual.Construction.At.coefficient size q (v .fst) (x .fst)
  reads = Argument.reads

  separates : (x y : Cochain.Construction.Gr d p q .fst)
    → ((v : Index) → coefficient v .fst x ≡ coefficient v .fst y) → x ≡ y
  separates = Argument.separates
