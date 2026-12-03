{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinLayerCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; makeIsGroupHom)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr; coHomRedGr; coHomFun∙)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (plus)
import HopfInvariantOne.Geometry.ColoredJoinTotalLayers as L
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as Parameters
import HopfInvariantOne.Geometry.FiniteWedgeCohomology as Finite
import HopfInvariantOne.Geometry.ColoredJoinSphereShift as Sphere

pointwise : {T : Type₀} {A B : T → AbGroup ℓ-zero} (f : (t : T) → AbGroupEquiv (A t) (B t))
  → AbGroupEquiv (ΠAbGroup A) (ΠAbGroup B)
pointwise f .fst = isoToEquiv (codomainIsoDep λ t → equivToIso (f t .fst))
pointwise f .snd = makeIsGroupHom λ x y → funExt λ t → IsGroupHom.pres· (f t .snd) (x t) (y t)

module At (B : Type₀) (b₀ : B) (m s t : ℕ) (G : AbGroup ℓ-zero) where
  module Layer = L.At B b₀ m s
  T = Parameters.Label m s
  P = Layer.Parameters
  d = s + t
  rows : T → Pointed₀
  rows u = plus (P u) ⋀∙ S₊∙ s
  module W = Finite.At T (Finite.finite-labels m s) rows G d
  coefficient : (u : T) → AbGroupEquiv (coHomRedGr d G (rows u)) (coHomGr t G (P u))
  coefficient u = Sphere.coefficient (P u) G s t

  abstract
    coordinates : AbGroupEquiv (coHomRedGr d G Layer.Layer) (ΠAbGroup λ u → coHomGr t G (P u))
    coordinates = compGroupEquiv (Sphere.pull G d (invEquiv∙ Layer.chart))
      (compGroupEquiv W.coordinates (pointwise coefficient))

    on-cell : (v : coHomRedGr d G Layer.Layer .fst) (u : T) →
      coordinates .fst .fst v u ≡ coefficient u .fst .fst
        (coHomFun∙ d (W.W.enter u) (coHomFun∙ d (≃∙map (invEquiv∙ Layer.chart)) v))
    on-cell v u = refl
