{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.CircleFifth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat.Base using (ℕ; suc; predℕ)
open import Cubical.Data.Nat.Properties using (snotz; isSetℕ; module PlusBis)
open PlusBis using (_+'_; +'-assoc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (SES→isEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.Unit using (GroupIsoUnitGroup→isContr; isContr→≡UnitGroup)
open import Cubical.Algebra.Group.ZAction using (groupEquivPresGen)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.Sn.Base using (S₊; ptSn)
open import Cubical.HITs.Susp using (congSuspIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Truncation using (setTruncTrunc2Iso; propTruncTrunc1Iso)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; Iso-EM-ΩEM+1)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Connected using (H⁰-connected)
open import Cubical.ZCohomology.Groups.Unit using (Hⁿ-contrType≅0)
open import Cubical.ZCohomology.Groups.Sn using (Hⁿ-Sᵐ≅0)
open import Cubical.ZCohomology.Gysin using (module Gysin)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (1⌣; rUnit⌣; assoc-⌣)
import SyntheticGeometry.BS3.TorusSource as Source
import TorusSmallRestriction as Small
open Small using (BT)

open import TorusEulerSquare using (module Bundle)

private
  paths : (x y : typ BT) → ST.∥ x ≡ y ∥₂
  paths x y = Iso.inv setTruncTrunc2Iso (fst (isConnectedPath 2 (isConnectedEM {G' = ℤAbGroup} 2) x y))

  h0 = GroupIso→GroupEquiv (H⁰-connected (pt BT) (λ x →
    ST.rec (isProp→isSet PT.squash₁) PT.∣_∣₁ (paths (pt BT) x)))

private
  circle-bundle = λ (u : typ BT) → pt BT ≡ u
  module C = Bundle circle-bundle 0
    (compIso (invIso (Iso-EM-ΩEM+1 1)) (equivToIso (Source.Circle.equivalence .fst)))
  vanish-circle : (k : ℕ) → isContr (coHom (suc k) C.G.E')
  vanish-circle k = GroupIsoUnitGroup→isContr
    (invGroupIso (Hⁿ-contrType≅0 k (isContrSingl (pt BT))))
abstract
  c : coHom 2 (typ BT)
  c = C.G.e


  cup-zero : GroupEquiv (coHomGr 0 (typ BT)) (coHomGr 2 (typ BT))
  cup-zero = C.cup 0 (C.restriction 1 (vanish-circle 0) (vanish-circle 1))

  at-zero : fst (fst cup-zero) 1⌣ ≡ c
  at-zero = rUnit⌣ 2 c

  up : (n : ℕ) → GroupEquiv (coHomGr (suc n) (typ BT)) (coHomGr (suc n +' 2) (typ BT))
  up n = C.cup (suc n) (C.restriction (suc (n Cubical.Data.Nat.Base.+ 1)) (vanish-circle (n Cubical.Data.Nat.Base.+ 1)) (vanish-circle (suc (n Cubical.Data.Nat.Base.+ 1))))

  step : (n : ℕ) (v : coHom (suc n) (typ BT)) → fst (fst (up n)) v ≡ v ⌣ c
  step n v = refl

coordinate : GroupEquiv (coHomGr 2 (typ BT)) ℤGroup
coordinate = compGroupEquiv (invGroupEquiv cup-zero) h0

unit : fst (fst coordinate) c ≡ pos 1
unit = cong (fst (fst h0)) (cong (invEq (fst cup-zero)) (sym at-zero) ∙ retEq (fst cup-zero) 1⌣)

