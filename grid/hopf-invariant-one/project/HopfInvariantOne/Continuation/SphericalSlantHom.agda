{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SphericalSlantHom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom∙)
import HopfInvariantOne.Geometry.ReducedExternalCupLinearity as Bilinear
import HopfInvariantOne.Geometry.SphereFundamentalCross as Gen
import HopfInvariantOne.Continuation.SphericalSlantPullback as Slant

module At (X : Pointed₀) (p q : ℕ) where
  private
    S = S₊∙ q
    A = coHomRedGr p ℤ/2 X
    B = coHomRedGr (p + q) ℤ/2 (X ⋀∙ S)
    module S₀ = Slant.At X p q
    module G = AbGroupStr (B .snd)
    cup = Bilinear.At.left-hom X S p q (Gen.Top.generator q)
  read : AbGroupHom B A
  read = S₀.read , makeIsGroupHom λ u v → S₀.injects _ _
    (sym (S₀.expansion (u G.+ v)) ∙ cong₂ G._+_ (S₀.expansion u) (S₀.expansion v)
      ∙ sym (IsGroupHom.pres· (cup .snd) (S₀.read u) (S₀.read v)))
  along : {Y : Pointed₀} (v : S →∙ Y) → AbGroupHom (coHomRedGr (p + q) ℤ/2 (X ⋀∙ Y)) A
  along v = compGroupHom (coHomHom∙ (p + q) (S₀.Along.inc v)) read
