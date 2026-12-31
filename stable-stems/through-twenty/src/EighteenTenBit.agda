{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenTenBit where

-- The normalized lift has order dividing four. Its double, if
-- nonzero, is 2a by the same η detector on C₄ ⊕ C₂. In that case
-- translating by a gives the remaining independent involution.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import EighteenNineBound using (d; E₉)
open import EighteenTenPeriod using (B; p; double)
open import EighteenNineImage as Image using (module D; chart; first; second)
open import EighteenOctonionicCharts using (z)
open import EighteenTenEta using (read; off; seen)
open import EighteenTenOutside using (selected; short; outside)
import InvolutionCorrection
open IsGroupHom

private
  h = compGroupHom (GroupEquiv→GroupHom chart) D.include

  abstract
    mono : isInjective h
    mono v t = sym (retEq (fst chart) v) ∙ cong (invEq (fst chart))
      (Σ≡Prop (λ _ → T.squash₁) t ∙ sym (pres1 (snd chart))) ∙ retEq (fst chart) _

    contains : isInIm h (fst p selected)
    contains = T.map (λ { (v , t) → invEq (fst chart) v ,
      cong fst (secEq (fst chart) v) ∙ t }) (double 2 selected short)

open InvolutionCorrection.Repair d E₉ z Image.order Image.large h mono first read off
  (λ t → seen (cong (fst read) (sym second) ∙ t)) selected short outside contains
  public using (generator; order; separate; correction)
