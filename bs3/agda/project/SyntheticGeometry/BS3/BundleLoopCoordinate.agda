{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.BundleLoopCoordinate where

-- A loop coordinate read from the actual family transport.  The optional
-- legacy comparison retains both pointed coordinates and their exact
-- fiber bases; it does not identify a coordinate change with the identity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Loopspace using (Ω)
import SyntheticGeometry.BS3.TorusFiber as Transport

module Family {ℓB ℓP ℓS : Level} (B : Pointed ℓB) (P : typ B → Type ℓP)
  (contract : isContr (Σ (typ B) P)) (p₀ : P (pt B))
  (S : Pointed ℓS) (basis : (P (pt B) , p₀) ≃∙ S) where

  module T = Transport.Family P (pt B) p₀ contract using (transport-equiv)
  loops : Ω B ≃∙ S
  loops = compEquiv∙ (T.transport-equiv (pt B) , transportRefl p₀) basis
  sphere-to-loops : S ≃∙ Ω B
  sphere-to-loops = invEquiv∙ loops

  loops-transport : (p : pt B ≡ pt B)
    → loops .fst .fst p ≡ basis .fst .fst (subst P p p₀)
  loops-transport p = refl

  inverse-fiber : (x : typ S)
    → subst P (sphere-to-loops .fst .fst x) p₀ ≡ invEq (basis .fst) x
  inverse-fiber x = sym (retEq (basis .fst) (subst P (sphere-to-loops .fst .fst x) p₀))
    ∙ cong (invEq (basis .fst)) (secEq (loops .fst) x)

  module Legacy (old-basis : (P (pt B) , p₀) ≃∙ S)
    (old-loops : Ω B ≃∙ S)
    (old-readback : (p : pt B ≡ pt B)
      → old-loops .fst .fst p ≡ old-basis .fst .fst (subst P p p₀)) where

    coordinate-change : S ≃∙ S
    coordinate-change = compEquiv∙ (invEquiv∙ basis) old-basis
    old-inverse : S ≃∙ Ω B
    old-inverse = invEquiv∙ old-loops

    forward-comparison : (x : typ S)
      → old-loops .fst .fst (sphere-to-loops .fst .fst x)
        ≡ coordinate-change .fst .fst x
    forward-comparison x = old-readback (sphere-to-loops .fst .fst x)
      ∙ cong (old-basis .fst .fst) (inverse-fiber x)

    inverse-comparison : (x : typ S)
      → old-inverse .fst .fst (coordinate-change .fst .fst x)
        ≡ sphere-to-loops .fst .fst x
    inverse-comparison x = isoFunInjective (equivToIso (old-loops .fst)) _ _
      (secEq (old-loops .fst) (coordinate-change .fst .fst x) ∙ sym (forward-comparison x))

    pointed-comparison :
      ≃∙map old-inverse ∘∙ ≃∙map coordinate-change ≡ ≃∙map sphere-to-loops
    pointed-comparison = →∙Homogeneous≡ (isHomogeneousPath (typ B) refl)
      (funExt inverse-comparison)
