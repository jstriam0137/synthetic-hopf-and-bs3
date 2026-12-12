{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedProjectiveMapAxes where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (rightDistr-⌣)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import ConnectedCohomologyPullback as Connected
import SyntheticGeometry.BS3.TorusSource as Source
import TorusSmallRestriction as Small
import TorusEulerSquare as Euler
import StemThree.MixedCoverSphereDegree as Sphere
import SmallProjectiveDesuspension as Stage
open import MixedAxisConnectivity as Axis public using (module CP)
open import MixedAxisPrimitive using (primitive-image)

generator : coHom 2 (S₊ 2)
generator = ST.∣ Tr.∣_∣ₕ {n = 4} ∣₂

Signed : coHom 2 (S₊ 2) → Type₀
Signed x = (x ≡ generator) ⊎ (x ≡ -ₕ_ {n = 2} generator)

private
  -- Pair a class with c and read the coefficient of c².
  cup-c : GroupHom (coHomGr 2 (typ Small.BT)) (coHomGr 4 (typ Small.BT))
  cup-c = (λ x → _⌣_ {n = 2} {m = 2} x Euler.c) , makeIsGroupHom (λ x y → rightDistr-⌣ 2 2 x y Euler.c)

  abstract
    χ : GroupHom (coHomGr 2 (typ Small.BT)) ℤGroup
    χ = compGroupHom cup-c (GroupEquiv→GroupHom Euler.square-coordinate)

    χ-unit : fst χ Euler.c ≡ pos 1
    χ-unit = Euler.square-at-one

  abstract
    signed : (f : S₊ 2 → typ Small.BT) → isConnectedFun 4 f → Signed (coHomFun 2 f Euler.c)
    signed f con = primitive-image (coHomGr 2 (typ Small.BT)) (coHomGr 2 (S₊ 2))
      (Connected.restriction 1 f con) Euler.c χ χ-unit
      (Sphere.degree 1) generator (Sphere.generator-unit 1)

module WithChart (chart : CP.HP 1 ≃ S₊ 2) where
  open Axis.WithChart chart public
  line-signed : Signed (coHomFun 2 line Euler.c)
  line-signed = signed line line-connected

open WithChart Stage.line public

module WithModel (chart : typ Small.BT ≃ Tr.∥ S₊ 2 ∥ 4) where
  open Axis.WithModel chart public
  model-signed : Signed (coHomFun 2 model Euler.c)
  model-signed = signed model model-connected

open WithModel (fst Source.torus-source) public
