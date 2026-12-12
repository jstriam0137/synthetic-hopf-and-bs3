{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedSlantCalibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
import StemThree.MixedCoverSphereDegree as Coord
import JamesQuadraticCollapse as Primitive
import ConnectedCohomologyPullback as Connected
import MixedSphereFour as Four
import MixedStableClass as Two
import MixedSlant as S
import MixedSlantCoefficient as C
import MixedSlantUnitTest as Test
import SignedProjectiveCube as O

slant : typ S.W → coHomK 2
slant = S.slantClass Four.bottom

private
  -- A 4-connected map from a sphere gives a coordinate. A map on which
  -- another class evaluates to one detects primitivity independently.
  compare-tests : (A : Type₀) (i : S₊ 2 → A) (conn : isConnectedFun 4 i)
    (a t : coHom 2 A) → coHomFun 2 i a ≡ C.sphere-class
    → (Σ[ h ∈ (S₊ 2 → A) ] (coHomFun 2 h t ≡ C.sphere-class))
    → (t ≡ a) ⊎ (t ≡ -ₕ a)
  compare-tests A i conn a t ia (h , ht) =
    Primitive.Primitive.sign (coHomGr 2 A) chart a t generator test hits
    where
    chart : GroupIso (coHomGr 2 A) ℤGroup
    chart = compGroupIso (GroupEquiv→GroupIso (Connected.restriction 1 i conn)) (Coord.degree 1)
    reads : Iso.fun (fst chart) a ≡ pos 1
    reads = cong (Iso.fun (fst (Coord.degree 1))) ia ∙ Coord.generator-unit 1
    generator : Iso.inv (fst chart) (pos 1) ≡ a
    generator = sym (cong (Iso.inv (fst chart)) reads) ∙ Iso.ret (fst chart) a

    test : GroupHom (coHomGr 2 A) ℤGroup
    test = compGroupHom (coHomMorph 2 h) (GroupIso→GroupHom (Coord.degree 1))
    hits : fst test t ≡ pos 1
    hits = cong (Iso.fun (fst (Coord.degree 1))) ht ∙ Coord.generator-unit 1

-- Only the sign of the comparison is needed. No lift is chosen globally.
signed-class : PT.∥ (ST.∣ slant ∣₂ ≡ ST.∣ O.stable-class ∣₂)
  ⊎ (ST.∣ slant ∣₂ ≡ -ₕ ST.∣ O.stable-class ∣₂) ∥₁
signed-class = PT.map (compare-tests (typ S.W) Two.bottom-inclusion Two.bottom-connected
    ST.∣ O.stable-class ∣₂ ST.∣ slant ∣₂ (cong ST.∣_∣₂ (funExt Two.stable-on-bottom)))
  (Test.On.unit-test Four.bottom Four.bottom-unit)
