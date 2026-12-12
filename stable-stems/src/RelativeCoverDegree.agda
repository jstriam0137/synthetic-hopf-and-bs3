{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module RelativeCoverDegree where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (Group)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
import RelativeBottomCollapse as R
open import RelativeFiveSphereInteger using (relative-coordinate)

open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.ZAction using (1∈Im→isEquivℤ)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import RelativeFiveSphereCover using (spherical-cover; cover-onto)

private
  module Normalize (G : Group ℓ-zero)
    (r : GroupEquiv G ℤGroup) (s : GroupHom ℤGroup G) (onto : isSurjective s) where
    detect = compGroupHom s (GroupEquiv→GroupHom r)
    auto : isEquiv (fst detect)
    auto = 1∈Im→isEquivℤ detect (PT.map (λ { (z , p) → z ,
      cong (fst (fst r)) p ∙ secEq (fst r) (pos 1) }) (onto (invEq (fst r) (pos 1))))
    basis : GroupEquiv ℤGroup G
    basis = (fst s , lCancelIsEquiv (fst (fst r)) (fst s) auto (snd (fst r))) , snd s

module Calibrate (F : Pointed₀) (f : S₊∙ 5 →∙ F) (surj : isSurjective (π'∘∙Hom {A = S₊∙ 5} {B = F} 4 f))
  (coord : GroupEquiv (π'Gr 4 F) ℤGroup) where

  G = π'Gr 4 F
  post = π'∘∙Hom {A = S₊∙ 5} {B = F} 4 f
  column = compGroupHom (GroupEquiv→GroupHom (degree-basis 4)) post
  onto : isSurjective column
  onto y = PT.map (λ { (x , p) → invEq (fst (degree-basis 4)) x ,
    cong (fst post) (secEq (fst (degree-basis 4)) x) ∙ p }) (surj y)
  one : fst column (pos 1) ≡ ST.∣ f ∣₂
  one = cong (fst post) (degree-basis-at-one 4) ∙ cong ST.∣_∣₂ (∘∙-idˡ f)
  module N = Normalize G coord column onto

  abstract
    degree : GroupEquiv (π'Gr 4 F) ℤGroup
    degree = invGroupEquiv N.basis
    degree-at-one : fst (fst degree) ST.∣ f ∣₂ ≡ pos 1
    degree-at-one = cong (invEq (fst N.basis)) (sym one) ∙ retEq (fst N.basis) (pos 1)

module Actual = Calibrate R.C spherical-cover cover-onto relative-coordinate
open Actual public using (degree) renaming (degree-at-one to degree-cover)
