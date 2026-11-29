{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.OrbitDelooping where

-- The finite-orbit endpoint uses the actual BAut(Bool) triple-join
-- projective plane and its native circle-Hopf cover comparison.
-- A produced contraction of the actual geometric double pushout is the
-- remaining input of this generic assembly theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnected)
import SyntheticGeometry.MarkedOrbitDiagram as Marked
import SyntheticGeometry.QuaternionicProjectiveSpace as Projective
open import SyntheticGeometry.BS3.ProjectivePlane

module MarkedPlane {W : Type₁} (A D : W → Type₀)
  (set-A : (w : W) → isSet (A w))
  (set-D : (w : W) → isSet (D w)) where

  module Marks = Marked.Markings {ℓ = ℓ-suc ℓ-zero} A D set-A set-D

  module Maps (axis-map : Marks.AxisMarks → Plane)
    (diagonal-map : Marks.DiagonalMarks → Plane)
    (agreement : (w : W) (a : A w) (d : D w)
      → axis-map (w , a) ≡ diagonal-map (w , d))
    (axis-map-groupoid-fibres : isOfHLevelFun 3 axis-map)
    (diagonal-map-groupoid-fibres : isOfHLevelFun 3 diagonal-map) where

    module Assembly = Marks.Polar axis-map diagonal-map agreement
      axis-map-groupoid-fibres diagonal-map-groupoid-fibres
    module Based = Assembly.Pointed plane-point

    open Assembly public

    loops-sphere : isContr geometric-total
      → ((Based.base-point ≡ Based.base-point) , refl) ≃∙ S₊∙ 3
    loops-sphere contract = compEquiv∙ (Based.loops-as-left-cover contract)
      projective-plane-connected-cover

    delooping : isContr geometric-total
      → Σ[ B ∈ Pointed (ℓ-suc ℓ-zero) ]
        isConnected 2 (B .fst) × (((B .snd ≡ B .snd) , refl) ≃∙ S₊∙ 3)
    delooping contract = Based.Base∙ , Based.base-connected contract , loops-sphere contract

    module Consequences (contract : isContr geometric-total) where
      module Quaternionic = Projective.Quaternionic Base Based.base-point (loops-sphere contract)
      module Infinite = Quaternionic.Infinite (Based.base-connected contract)

      projective-limit : Quaternionic.HP∞ ≃ Base
      projective-limit = Infinite.infinity-equiv
