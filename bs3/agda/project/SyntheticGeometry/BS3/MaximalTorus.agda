{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.MaximalTorus where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Susp as S
import SyntheticGeometry.ConnectedCover as Cover
import SyntheticGeometry.BS3.TorusSource as Source
import SyntheticGeometry.BS3.TorusFiber as Fiber
open import SyntheticGeometry.BS3.ProjectivePlane

private
  variable ℓB ℓP : Level

module SphereCover = Cover.TruncatedMap 3 axis-sphere-to-plane
  (λ y → isOfHLevelSuc 2 (axis-sphere-to-plane-truncated y)) using (cover-equiv)

module PlaneVertex (B : Pointed ℓB) (P : typ B → Type ℓP)
  (contract : isContr (Σ (typ B) P)) (p₀ : P (pt B))
  (plane : Tr.∥ Plane ∥ 4 → typ B) (plane-pointed : plane Tr.∣ plane-point ∣ ≡ pt B)
  (plane-chart : (b : Tr.∥ Plane ∥ 4) → P (plane b) ≃ Cover.Cover 4 Plane b)
  (plane-point-chart : plane-chart Tr.∣ plane-point ∣ .fst (subst P (sym plane-pointed) p₀)
    ≡ (plane-point , refl)) where

  sphere-vertex : Tr.∥ S₊ 2 ∥ 4 → typ B
  sphere-vertex b = plane (Tr.map axis-sphere-to-plane b)

  sphere-chart : (b : Tr.∥ S₊ 2 ∥ 4) → P (sphere-vertex b) ≃ Cover.Cover 4 (S₊ 2) b
  sphere-chart b = compEquiv (plane-chart (Tr.map axis-sphere-to-plane b))
    (invEquiv (SphereCover.cover-equiv b))

  sphere-point-chart : sphere-chart Tr.∣ S.north ∣ .fst (subst P (sym plane-pointed) p₀)
    ≡ (S.north , refl)
  sphere-point-chart = cong (invEq (SphereCover.cover-equiv Tr.∣ S.north ∣)) plane-point-chart
    ∙ retEq (SphereCover.cover-equiv Tr.∣ S.north ∣) (S.north , refl)

  module SphereFiber = Fiber.CoverInclusion (S₊∙ 2) B P contract p₀ sphere-vertex
    plane-pointed sphere-chart sphere-point-chart
    using (equivalence; pointed-equivalence; sphere-coordinate)

  maximal-torus : EM∙ ℤAbGroup 2 →∙ B
  maximal-torus = (λ x → sphere-vertex (Source.torus-source .fst .fst x)) , plane-pointed

  source-fiber : fiber (maximal-torus .fst) (pt B) ≃ fiber sphere-vertex (pt B)
  source-fiber = Σ-cong-equiv-fst (Source.torus-source .fst)

  torus-fiber : (fiber (maximal-torus .fst) (pt B) , (0ₖ {G = ℤAbGroup} 2 , maximal-torus .snd)) ≃∙ S₊∙ 2
  torus-fiber = compEquiv source-fiber SphereFiber.equivalence , SphereFiber.pointed-equivalence .snd

  fiber-coordinate : (z : fiber (maximal-torus .fst) (pt B))
    → Tr.∣ torus-fiber .fst .fst z ∣ ≡ Source.torus-source .fst .fst (fst z)
  fiber-coordinate z = SphereFiber.sphere-coordinate (source-fiber .fst z)
