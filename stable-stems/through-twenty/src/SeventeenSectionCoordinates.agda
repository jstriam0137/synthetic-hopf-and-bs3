{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SeventeenSectionCoordinates where

-- Right multiplication by η sends (a,b) to (a,0,b,0).
-- Right multiplication by ν sends (a,b) to (0,b,0,0).
-- The unfilled last coordinate detects the filtration-nine class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; compGroupHom; makeIsGroupHom)
open import EighthClassification using (Klein; C₂)
open import SeventeenMarked using (Four; i; j; k)
import FourteenStable
import SixteenMarked
import SeventeenMarked
import EtaStarSection as Eta
import KappaNuSection as Nu
import EightColumnMaps
open IsGroupHom

module Fourteen = FourteenStable.Section 3
module Sixteen = SixteenMarked.Section 1
module Target = SeventeenMarked.Section 0

by-η by-ν : GroupHom Klein Four
by-η = compGroupHom (GroupEquiv→GroupHom Sixteen.equivalence)
  (compGroupHom Eta.product Target.coordinates)
by-ν = compGroupHom (GroupEquiv→GroupHom Fourteen.equivalence)
  (compGroupHom Nu.product Target.coordinates)

private
  η-column ν-column : GroupHom Klein Four
  η-column = (λ x → fst x , fzero , snd x , fzero) , makeIsGroupHom (λ _ _ → refl)
  ν-column = (λ x → fzero , snd x , fzero , fzero) , makeIsGroupHom (λ _ _ → refl)
  read = fst Target.coordinates

  abstract
    star : read (fst Eta.product Sixteen.star) ≡ i
    star = cong read (sym (retEq (fst Eta.target) _) ∙
      cong (invEq (fst Eta.target)) (Eta.read-product SixteenMarked.η*)) ∙ Target.reads-star

    high : read (fst Eta.product Sixteen.high) ≡ k
    high = cong read (sym (retEq (fst Eta.target) _) ∙
      cong (invEq (fst Eta.target)) (Eta.read-product SixteenMarked.filtration-seven))
      ∙ Target.reads-eighth

    kappa : read Nu.κν ≡ j
    kappa = cong read (sym (retEq (fst Nu.target) _) ∙
      cong (invEq (fst Nu.target)) Nu.marked) ∙ Target.reads-middle

abstract
  eta : (x : fst Klein) → fst by-η x ≡ (fst x , fzero , snd x , fzero)
  eta = EightColumnMaps.At.agree by-η η-column
    (cong (λ u → read (fst Eta.product u)) Sixteen.star-mark ∙ star)
    (cong (λ u → read (fst Eta.product u)) Sixteen.high-mark ∙ high)

  nu : (x : fst Klein) → fst by-ν x ≡ (fzero , snd x , fzero , fzero)
  nu = EightColumnMaps.At.agree by-ν ν-column
    (cong read (cong (fst Nu.product) Fourteen.first ∙ Nu.vanishes) ∙ pres1 (snd Target.coordinates))
    (cong (λ u → read (fst Nu.product u)) Fourteen.second ∙ kappa)

private
  project : GroupHom Four Klein
  project = (λ x → fst x , fst (snd (snd x))) , makeIsGroupHom (λ _ _ → refl)

  last : GroupHom Four C₂
  last = (λ x → snd (snd (snd x))) , makeIsGroupHom (λ _ _ → refl)

retract-η : GroupHom Eta.Y Eta.X
retract-η = compGroupHom Target.coordinates
  (compGroupHom project (GroupEquiv→GroupHom Sixteen.equivalence))

detector : GroupHom Eta.Y C₂
detector = compGroupHom Target.coordinates last

abstract
  retracts : (x : fst Eta.X) → fst retract-η (fst Eta.product x) ≡ x
  retracts x = cong (λ z → fst retract-η (fst Eta.product z)) (sym (secEq e x))
    ∙ cong (λ z → fst e (fst project z)) (eta (invEq e x)) ∙ secEq e x
    where
    e : fst Klein ≃ fst Eta.X
    e = fst Sixteen.equivalence

  injective : isInjective Eta.product
  injective x p = sym (retracts x) ∙ cong (fst retract-η) p ∙ pres1 (snd retract-η)

  kills-η : (x : fst Eta.X) → fst detector (fst Eta.product x) ≡ fzero
  kills-η x = cong (λ z → fst detector (fst Eta.product z)) (sym (secEq e x))
    ∙ cong (fst last) (eta (invEq e x))
    where
    e : fst Klein ≃ fst Eta.X
    e = fst Sixteen.equivalence

  kills-ν : (x : fst Nu.X) → fst detector (fst Nu.product x) ≡ fzero
  kills-ν x = cong (λ z → fst detector (fst Nu.product z)) (sym (secEq e x))
    ∙ cong (fst last) (nu (invEq e x))
    where
    e : fst Klein ≃ fst Nu.X
    e = fst Fourteen.equivalence

  detects : fst detector Target.ninth ≡ fone
  detects = cong (fst last) Target.reads-ninth
