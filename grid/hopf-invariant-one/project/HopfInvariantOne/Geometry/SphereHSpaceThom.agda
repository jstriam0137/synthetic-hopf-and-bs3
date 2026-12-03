{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.SphereHSpaceThom where

-- General predecessor results instantiated for an ARBITRARY positive
-- sphere with a two-sided unital multiplication.  The cup-square equation
-- concerns the actual mapping cofiber of the constructed Hopf map.
-- This does not yet identify reduction mod 2 or any Steenrod operation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order using (_<_; <-irrefl)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn using (S₊; S₊∙; isConnectedPathSⁿ)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.HITs.Pushout.Base using (cofib)
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.Homotopy.Connected using (isConnectedSubtr')
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import HopfInvariantOne.Geometry.HSpaceCoherence
  using (RawHSpace; forget-unit-coherence)
import HopfInvariantOne.Predecessor.SphericalHopfTransport as Hopf
open import HopfInvariantOne.Predecessor.SphericalThom using (Classes)
import HopfInvariantOne.Predecessor.SphericalThom as Thom

-- This small connectivity lemma is the generic part of the predecessor's
-- SphericalHopfFromTranslations; its four-case indexing is not imported.
positive-sphere-paths : (n : ℕ) (x y : S₊ (suc n)) → ∥ x ≡ y ∥₁
positive-sphere-paths n x y = Iso.inv propTruncTrunc1Iso
  (fst (isConnectedSubtr' n 1 (isConnectedPathSⁿ n x y)))

dimension-gap : (n : ℕ) → suc n < 2 + 2 · n
dimension-gap n = n ,
  (+-suc n (suc n) ∙ cong suc (+-suc n n)
    ∙ cong (λ k → suc (suc k)) (sym (·2≡∘diag+ n)))

different-dimensions : (n : ℕ) → suc n ≡ 2 + 2 · n → ⊥
different-dimensions n p = <-irrefl
  (subst (suc n <_) (sym p) (dimension-gap n))

module FromRaw (n : ℕ) (raw : RawHSpace (S₊∙ (suc n))) where

  private
    module R = RawHSpace raw

  module Fibration = Hopf.Transport n (S₊∙ (suc n)) R.μ R.left-unit R.right-unit
    (positive-sphere-paths n) (idEquiv (S₊ (suc n)))

  open Fibration public using
    (sphere-map; family; total-space-equiv; north-sphere-fibre; meridian-transport)

  private
    module T = Thom.SphereFamily n (2 + 2 · n) (different-dimensions n)
      north family (idEquiv (S₊ (suc n))) total-space-equiv

  attachment : Type
  attachment = cofib sphere-map

  integral-classes : Classes (2 + n) attachment
  integral-classes = T.classes

  module IntegralClasses = Classes integral-classes

  integral-cup-square :
    (IntegralClasses.lower .fst .fst (pos 1) ⌣ IntegralClasses.lower .fst .fst (pos 1))
      ≡ IntegralClasses.upper .fst .fst (pos 1)
  integral-cup-square = IntegralClasses.cup-square

  integral-coefficient-one :
    invEq (IntegralClasses.upper .fst)
      (IntegralClasses.lower .fst .fst (pos 1) ⌣ IntegralClasses.lower .fst .fst (pos 1))
      ≡ pos 1
  integral-coefficient-one = IntegralClasses.coefficient

  -- The displayed total-space equivalence also supplies a concrete source
  -- point at which the constructed map is pointed.  Comparison with the
  -- library's fixed sphere point is a separate pointed identification.
  source-point : S₊ (3 + 2 · n)
  source-point = total-space-equiv .fst (north , pt (S₊∙ (suc n)))

  sphere-map-at-source-point : sphere-map source-point ≡ north
  sphere-map-at-source-point = cong fst
    (retEq total-space-equiv (north , pt (S₊∙ (suc n))))

  pointed-sphere-map : (S₊ (3 + 2 · n) , source-point) →∙ S₊∙ (2 + n)
  pointed-sphere-map = sphere-map , sphere-map-at-source-point

module FromHSpace (n : ℕ) (h : HSpace (S₊∙ (suc n))) where
  open FromRaw n (forget-unit-coherence h) public

IntegralHopfData : ℕ → Type
IntegralHopfData n = Σ[ f ∈ (S₊ (3 + 2 · n) → S₊ (2 + n)) ]
  Classes (2 + n) (cofib f)

raw-sphere-integral-hopf : (n : ℕ)
  → RawHSpace (S₊∙ (suc n)) → IntegralHopfData n
raw-sphere-integral-hopf n raw = FromRaw.sphere-map n raw , FromRaw.integral-classes n raw

sphere-integral-hopf : (n : ℕ)
  → HSpace (S₊∙ (suc n)) → IntegralHopfData n
sphere-integral-hopf n h = raw-sphere-integral-hopf n (forget-unit-coherence h)
