{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module BS3TorusCharacteristicClass where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (isContrUnit)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Unit using (Hⁿ-contrType≅0)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.Unit using (GroupIsoUnitGroup→isContr)
import TorusSmallRestriction as Small
import TorusEulerSquare as Euler
import CayleyDicksonTorusRestriction as Restricted
import ConnectedCohomologyPullback as Connected
import SphereTwoGysinPullback as Gysin

module S = Restricted.S
module Q = S.Quaternionic
torus = S.Torus.maximal-torus .fst

private
  abstract
    con : isConnected 4 S.BS3
    con = isOfHLevelRespectEquiv 0 (S.truncation-equiv 0) (T.isContr→isContrTrunc 4 Q.HP0-contractible)
    paths : (x y : S.BS3) → ST.∥ x ≡ y ∥₂
    paths x y = Iso.inv T.setTruncTrunc2Iso
      (fst (isConnectedPath 2 (isConnectedSubtr 3 1 con) x y))
    H¹ : isContr (coHom 1 S.BS3)
    H¹ = isOfHLevelRespectEquiv 0 (invEquiv (Connected.restriction 0 (Q.classifier 0)
      (isConnectedFunSubtr 3 1 _ (S.classifier-connected 0)) .fst))
      (isOfHLevelRespectEquiv 0
        (GroupIso→GroupEquiv (invGroupIso (Hⁿ-contrType≅0 0 Q.HP0-contractible)) .fst) isContrUnit)
    H² : isContr (coHom 2 S.BS3)
    H² = isOfHLevelRespectEquiv 0 (invEquiv (Connected.restriction 1 (Q.classifier 0)
      (S.classifier-connected 0) .fst))
      (isOfHLevelRespectEquiv 0
        (GroupIso→GroupEquiv (invGroupIso (Hⁿ-contrType≅0 1 Q.HP0-contractible)) .fst) isContrUnit)

module Torus = Gysin.At S.BS3∙ (typ Small.BT) torus (S.Torus.torus-fiber .fst) paths H¹ H²
open Torus public using (pullback)

characteristic-class : coHom 4 S.BS3
characteristic-class = invEq (pullback .fst) (Euler.c ⌣ Euler.c)

torus-square : coHomMorph 4 torus .fst characteristic-class ≡ Euler.c ⌣ Euler.c
torus-square = secEq (pullback .fst) (Euler.c ⌣ Euler.c)

coordinate : GroupEquiv (coHomGr 4 S.BS3) ℤGroup
coordinate = compGroupEquiv pullback Euler.square-coordinate

class-is-one : coordinate .fst .fst characteristic-class ≡ pos 1
class-is-one = cong (Euler.square-coordinate .fst .fst) torus-square ∙ Euler.square-at-one
