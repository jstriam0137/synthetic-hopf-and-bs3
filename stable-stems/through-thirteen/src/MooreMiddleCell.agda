{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreMiddleCell where

-- Collapse the two η-linked cells and keep the degree-13 Moore cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; merid)
import Cubical.HITs.Pushout as P
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import HopfInvariantOne.Geometry.CofiberCounit using
  (cofiber-map∙; cofiber-extension∙; extension-after-cofiber-map)
open import SuspendedClasses using (pointed)
open import ConeMarked using (Cη₁₀; η₁₀)
open import MooreEta using (M; H; G; module C; top)
open import MooreEtaCell
open import MooreEtaCellDouble using (send; root)
import ConeSuspension

private
  module B = ConeSuspension.At η₁₀
  p = merid (pt (S₊∙ 12))
  q = C.collapse
  to-Y = cofiber-map∙ (fst η₁₂) (fst attaching) (λ x → x) (fst i) (λ _ → refl)

collapse : Y →∙ S₊∙ 13
collapse = cofiber-extension∙ (fst attaching) north (fst q) (λ _ → p)

middle = π'∘∙Hom 19 collapse

private
  abstract
    on-cone : fst (collapse ∘∙ to-Y) ≡ (λ _ → north)
    on-cone = extension-after-cofiber-map (fst η₁₂) (fst attaching)
        (λ x → x) (fst i) (λ _ → refl) north (fst q) (λ _ → p)
      ∙ cong (λ r → fst (cofiber-extension∙ (fst η₁₂) north (λ _ → p i1) (λ _ → r)))
          (sym (rUnit p))
      ∙ funExt λ { (P.inl tt) → refl ; (P.inr x) → sym p ; (P.push x t) j → p (t ∧ ~ j) }

abstract
  extends : (x : fst H) → fst middle (fst forget x) ≡ fst top x
  extends = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    pointed (isConnectedSubtr 3 11 (sphereConnected 13))
      (collapse ∘∙ (inc ∘∙ g)) (q ∘∙ g) refl

  vanishes : (x : fst (π'Gr 17 Cη₁₀)) → isInKer middle (fst send x)
  vanishes = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    pointed (isConnectedSubtr 3 11 (sphereConnected 13))
      (collapse ∘∙ ((to-Y ∘∙ ≃∙map (B.equiv 2)) ∘∙ suspMap 18 (suspMap 17 g)))
      (const∙ _ _)
      (funExt λ z → funExt⁻ on-cone (fst (≃∙map (B.equiv 2)) (fst (suspMap 18 (suspMap 17 g)) z)))
