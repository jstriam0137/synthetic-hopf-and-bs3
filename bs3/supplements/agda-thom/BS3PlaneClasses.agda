{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BS3PlaneClasses where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat
open import Cubical.HITs.Pushout.Properties using (pushoutSwitchEquiv)
import Cubical.HITs.SetTruncation as ST
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.GroupStructure using (coHomGr)
open import Cubical.ZCohomology.Properties using (isoType→isoCohom)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import HopfResearch.SphericalThom using (Classes)
import SyntheticGeometry.BS3.Closed as Closed
import BS3Thom

open PlusBis

-- The constructed HP² lives one universe above its small mapping-cone
-- model. Cohomology pulls back across an equivalence between these levels.
module AlongEquivalence {ℓ} {X : Type₀} {Y : Type ℓ} (d : ℕ)
  (e : X ≃ Y) (c : Classes d X) where
  private
    change : (n : ℕ) → GroupEquiv (coHomGr n X) (coHomGr n Y)
    change n = GroupIso→GroupEquiv (isoType→isoCohom n (equivToIso e))

    natural : (u : coHom d X)
      → (change d .fst .fst u ⌣ change d .fst .fst u)
        ≡ change (d +' d) .fst .fst (u ⌣ u)
    natural = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

  lower : GroupEquiv ℤGroup (coHomGr d Y)
  lower = compGroupEquiv (Classes.lower c) (change d)

  upper : GroupEquiv ℤGroup (coHomGr (d +' d) Y)
  upper = compGroupEquiv (Classes.upper c) (change (d +' d))

  cup-square : (lower .fst .fst (pos 1) ⌣ lower .fst .fst (pos 1))
             ≡ upper .fst .fst (pos 1)
  cup-square = natural (Classes.lower c .fst .fst (pos 1))
    ∙ cong (change (d +' d) .fst .fst) (Classes.cup-square c)

module Quaternionic = AlongEquivalence 4
  (invEquiv (compEquiv Closed.Quaternionic.plane pushoutSwitchEquiv))
  BS3Thom.Quaternionic.classes

octonionic : Classes 8 (Closed.Octonion.Plane.Plane .fst)
octonionic = BS3Thom.Octonionic.classes
