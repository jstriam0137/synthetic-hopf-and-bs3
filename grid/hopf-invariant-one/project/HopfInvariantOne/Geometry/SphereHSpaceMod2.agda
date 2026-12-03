{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereHSpaceMod2 where

-- Arbitrary positive sphere H-spaces supply the actual mod-2 Thom class,
-- its nonzero synthetic top square, and the whole intermediate degree gap.
-- The Steenrod operation here is the imported synthetic operation itself.
-- No primary Adem equation or secondary obstruction is assumed or proved.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (fone)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (north)
open import Cubical.HITs.Pushout.Base using (cofib)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import HopfInvariantOne.Geometry.HSpaceCoherence
  using (RawHSpace; forget-unit-coherence)
import HopfInvariantOne.Geometry.SphereHSpaceThom as Integral
import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH; SqH-top)

open PlusBis

module FromRaw (n : ℕ) (raw : RawHSpace (S₊∙ (suc n))) where

  degree : ℕ
  degree = 2 + n

  module Fibration = Integral.FromRaw.Fibration n raw
  open Fibration public using
    (sphere-map; family; total-space-equiv; north-sphere-fibre; meridian-transport)

  private
    d = degree
    module T = Thom.SphereFamily n (2 + 2 · n) (Integral.different-dimensions n)
      north family (idEquiv (S₊ (suc n))) total-space-equiv

  attachment : Type
  attachment = cofib sphere-map

  mod2-classes : Thom.Classes d attachment
  mod2-classes = T.classes

  module Mod2Classes = Thom.Classes mod2-classes

  lower : coHom d ℤ/2 attachment
  lower = Mod2Classes.lower .fst .fst fone

  upper : coHom (d +' d) ℤ/2 attachment
  upper = Mod2Classes.upper .fst .fst fone

  cup-square : _⌣_ {G'' = ℤ/2Ring} lower lower ≡ upper
  cup-square = Mod2Classes.cup-square

  lower-nonzero : ¬ (lower ≡ 0ₕ d)
  lower-nonzero = Mod2Classes.lower-nonzero

  upper-nonzero : ¬ (upper ≡ 0ₕ (d +' d))
  upper-nonzero = Mod2Classes.upper-nonzero

  top-square : (p : d ≤ d) → SqH d d p lower ≡ upper
  top-square p = SqH-top d p lower ∙ cup-square

  top-square-nonzero : (p : d ≤ d) → ¬ (SqH d d p lower ≡ 0ₕ (d +' d))
  top-square-nonzero p zero-eq = upper-nonzero (sym (top-square p) ∙ zero-eq)

  cohomology-gap : (i : ℕ) → 0 < i → i < d
    → isContr (coHom (i +' d) ℤ/2 attachment)
  cohomology-gap = T.cohomology-gap

  intermediate-square-zero : (i : ℕ) → 0 < i → i < d → (p : i ≤ d)
    → SqH d i p lower ≡ 0ₕ (i +' d)
  intermediate-square-zero i positive below p =
    isContr→isProp (cohomology-gap i positive below) _ _

module FromHSpace (n : ℕ) (h : HSpace (S₊∙ (suc n))) where
  open FromRaw n (forget-unit-coherence h) public

Mod2HopfData : ℕ → Type
Mod2HopfData n = Σ[ f ∈ (S₊ (3 + 2 · n) → S₊ (2 + n)) ]
  Thom.Classes (2 + n) (cofib f)

raw-sphere-mod2-hopf : (n : ℕ)
  → RawHSpace (S₊∙ (suc n)) → Mod2HopfData n
raw-sphere-mod2-hopf n raw = FromRaw.sphere-map n raw , FromRaw.mod2-classes n raw

sphere-mod2-hopf : (n : ℕ)
  → HSpace (S₊∙ (suc n)) → Mod2HopfData n
sphere-mod2-hopf n h = raw-sphere-mod2-hopf n (forget-unit-coherence h)
