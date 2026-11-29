{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.NumericSphere where

-- Generated, source-bound collapse certificate.  The chosen missing
-- chamber is retained as a whole 2-cell throughout normalization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Sigma
import Cubical.HITs.S2.Base as Sphere
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp.Base using (S²≃SuspS¹)
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Octahedral.NumericFlags

private
  variable
    ℓ : Level

open import SyntheticGeometry.BS3.Octahedral.NumericCells

open import SyntheticGeometry.BS3.Octahedral.NumericNormalization

sphere-encode : {Y : Type ℓ} → (Sphere.S² → Y) → SphereCode Y
sphere-encode f = f Sphere.base , (λ i j → f (Sphere.surf i j))

sphere-decode : {Y : Type ℓ} → SphereCode Y → Sphere.S² → Y
sphere-decode (y , s) Sphere.base = y
sphere-decode (y , s) (Sphere.surf i j) = s i j

sphere-maps-Iso : (Y : Type ℓ) → Iso (Sphere.S² → Y) (SphereCode Y)
sphere-maps-Iso Y = iso sphere-encode sphere-decode (λ s → refl)
  (λ f → funExt λ { Sphere.base → refl ; (Sphere.surf i j) → refl })

maps-comparison-Iso : (Y : Type ℓ) → Iso (Sphere.S² → Y) (NumericFlags → Y)
maps-comparison-Iso Y = compIso (sphere-maps-Iso Y)
  (compIso (invIso (code-normalization-Iso Y)) (invIso (maps-code-Iso Y)))

collapse : NumericFlags → Sphere.S²
collapse v00 = Sphere.base
collapse v01 = Sphere.base
collapse v10 = Sphere.base
collapse v11 = Sphere.base
collapse v20 = Sphere.base
collapse v21 = Sphere.base
collapse e000 = Sphere.base
collapse e001 = Sphere.base
collapse e010 = Sphere.base
collapse e011 = Sphere.base
collapse e100 = Sphere.base
collapse e101 = Sphere.base
collapse e110 = Sphere.base
collapse e111 = Sphere.base
collapse e200 = Sphere.base
collapse e201 = Sphere.base
collapse e210 = Sphere.base
collapse e211 = Sphere.base
collapse f000 = Sphere.base
collapse f100 = Sphere.base
collapse f010 = Sphere.base
collapse f110 = Sphere.base
collapse f001 = Sphere.base
collapse f101 = Sphere.base
collapse f011 = Sphere.base
collapse f111 = Sphere.base
collapse (a0001 i) = Sphere.base
collapse (a0002 i) = Sphere.base
collapse (a0011 i) = Sphere.base
collapse (a0012 i) = Sphere.base
collapse (a0101 i) = Sphere.base
collapse (a0102 i) = Sphere.base
collapse (a0111 i) = Sphere.base
collapse (a0112 i) = Sphere.base
collapse (a1000 i) = Sphere.base
collapse (a1002 i) = Sphere.base
collapse (a1010 i) = Sphere.base
collapse (a1012 i) = Sphere.base
collapse (a1100 i) = Sphere.base
collapse (a1102 i) = Sphere.base
collapse (a1110 i) = Sphere.base
collapse (a1112 i) = Sphere.base
collapse (a2000 i) = Sphere.base
collapse (a2001 i) = Sphere.base
collapse (a2010 i) = Sphere.base
collapse (a2011 i) = Sphere.base
collapse (a2100 i) = Sphere.base
collapse (a2101 i) = Sphere.base
collapse (a2110 i) = Sphere.base
collapse (a2111 i) = Sphere.base
collapse (b0000 i) = Sphere.base
collapse (c0000 i) = Sphere.base
collapse (b0001 i) = Sphere.base
collapse (c0001 i) = Sphere.base
collapse (b0002 i) = Sphere.base
collapse (c0002 i) = Sphere.base
collapse (b1000 i) = Sphere.base
collapse (c1000 i) = Sphere.base
collapse (b1001 i) = Sphere.base
collapse (c1001 i) = Sphere.base
collapse (b1002 i) = Sphere.base
collapse (c1002 i) = Sphere.base
collapse (b0100 i) = Sphere.base
collapse (c0100 i) = Sphere.base
collapse (b0101 i) = Sphere.base
collapse (c0101 i) = Sphere.base
collapse (b0102 i) = Sphere.base
collapse (c0102 i) = Sphere.base
collapse (b1100 i) = Sphere.base
collapse (c1100 i) = Sphere.base
collapse (b1101 i) = Sphere.base
collapse (c1101 i) = Sphere.base
collapse (b1102 i) = Sphere.base
collapse (c1102 i) = Sphere.base
collapse (b0010 i) = Sphere.base
collapse (c0010 i) = Sphere.base
collapse (b0011 i) = Sphere.base
collapse (c0011 i) = Sphere.base
collapse (b0012 i) = Sphere.base
collapse (c0012 i) = Sphere.base
collapse (b1010 i) = Sphere.base
collapse (c1010 i) = Sphere.base
collapse (b1011 i) = Sphere.base
collapse (c1011 i) = Sphere.base
collapse (b1012 i) = Sphere.base
collapse (c1012 i) = Sphere.base
collapse (b0110 i) = Sphere.base
collapse (c0110 i) = Sphere.base
collapse (b0111 i) = Sphere.base
collapse (c0111 i) = Sphere.base
collapse (b0112 i) = Sphere.base
collapse (c0112 i) = Sphere.base
collapse (b1110 i) = Sphere.base
collapse (c1110 i) = Sphere.base
collapse (b1111 i) = Sphere.base
collapse (c1111 i) = Sphere.base
collapse (b1112 i) = Sphere.base
collapse (c1112 i) = Sphere.base
collapse (t00001 i j) = Sphere.surf i j
collapse (t00002 i j) = Sphere.base
collapse (t00010 i j) = Sphere.base
collapse (t00012 i j) = Sphere.base
collapse (t00020 i j) = Sphere.base
collapse (t00021 i j) = Sphere.base
collapse (t10001 i j) = Sphere.base
collapse (t10002 i j) = Sphere.base
collapse (t10010 i j) = Sphere.base
collapse (t10012 i j) = Sphere.base
collapse (t10020 i j) = Sphere.base
collapse (t10021 i j) = Sphere.base
collapse (t01001 i j) = Sphere.base
collapse (t01002 i j) = Sphere.base
collapse (t01010 i j) = Sphere.base
collapse (t01012 i j) = Sphere.base
collapse (t01020 i j) = Sphere.base
collapse (t01021 i j) = Sphere.base
collapse (t11001 i j) = Sphere.base
collapse (t11002 i j) = Sphere.base
collapse (t11010 i j) = Sphere.base
collapse (t11012 i j) = Sphere.base
collapse (t11020 i j) = Sphere.base
collapse (t11021 i j) = Sphere.base
collapse (t00101 i j) = Sphere.base
collapse (t00102 i j) = Sphere.base
collapse (t00110 i j) = Sphere.base
collapse (t00112 i j) = Sphere.base
collapse (t00120 i j) = Sphere.base
collapse (t00121 i j) = Sphere.base
collapse (t10101 i j) = Sphere.base
collapse (t10102 i j) = Sphere.base
collapse (t10110 i j) = Sphere.base
collapse (t10112 i j) = Sphere.base
collapse (t10120 i j) = Sphere.base
collapse (t10121 i j) = Sphere.base
collapse (t01101 i j) = Sphere.base
collapse (t01102 i j) = Sphere.base
collapse (t01110 i j) = Sphere.base
collapse (t01112 i j) = Sphere.base
collapse (t01120 i j) = Sphere.base
collapse (t01121 i j) = Sphere.base
collapse (t11101 i j) = Sphere.base
collapse (t11102 i j) = Sphere.base
collapse (t11110 i j) = Sphere.base
collapse (t11112 i j) = Sphere.base
collapse (t11120 i j) = Sphere.base
collapse (t11121 i j) = Sphere.base

maps-comparison-beta : {Y : Type ℓ} (f : Sphere.S² → Y)
  → Iso.fun (maps-comparison-Iso Y) f ≡ f ∘ collapse
maps-comparison-beta f = cong decode (normalization-inverse-beta (sphere-encode f)) ∙ funExt λ
  { v00 → refl
  ; v01 → refl
  ; v10 → refl
  ; v11 → refl
  ; v20 → refl
  ; v21 → refl
  ; e000 → refl
  ; e001 → refl
  ; e010 → refl
  ; e011 → refl
  ; e100 → refl
  ; e101 → refl
  ; e110 → refl
  ; e111 → refl
  ; e200 → refl
  ; e201 → refl
  ; e210 → refl
  ; e211 → refl
  ; f000 → refl
  ; f100 → refl
  ; f010 → refl
  ; f110 → refl
  ; f001 → refl
  ; f101 → refl
  ; f011 → refl
  ; f111 → refl
  ; (a0001 i) → refl
  ; (a0002 i) → refl
  ; (a0011 i) → refl
  ; (a0012 i) → refl
  ; (a0101 i) → refl
  ; (a0102 i) → refl
  ; (a0111 i) → refl
  ; (a0112 i) → refl
  ; (a1000 i) → refl
  ; (a1002 i) → refl
  ; (a1010 i) → refl
  ; (a1012 i) → refl
  ; (a1100 i) → refl
  ; (a1102 i) → refl
  ; (a1110 i) → refl
  ; (a1112 i) → refl
  ; (a2000 i) → refl
  ; (a2001 i) → refl
  ; (a2010 i) → refl
  ; (a2011 i) → refl
  ; (a2100 i) → refl
  ; (a2101 i) → refl
  ; (a2110 i) → refl
  ; (a2111 i) → refl
  ; (b0000 i) → refl
  ; (c0000 i) → refl
  ; (b0001 i) → refl
  ; (c0001 i) → refl
  ; (b0002 i) → refl
  ; (c0002 i) → refl
  ; (b1000 i) → refl
  ; (c1000 i) → refl
  ; (b1001 i) → refl
  ; (c1001 i) → refl
  ; (b1002 i) → refl
  ; (c1002 i) → refl
  ; (b0100 i) → refl
  ; (c0100 i) → refl
  ; (b0101 i) → refl
  ; (c0101 i) → refl
  ; (b0102 i) → refl
  ; (c0102 i) → refl
  ; (b1100 i) → refl
  ; (c1100 i) → refl
  ; (b1101 i) → refl
  ; (c1101 i) → refl
  ; (b1102 i) → refl
  ; (c1102 i) → refl
  ; (b0010 i) → refl
  ; (c0010 i) → refl
  ; (b0011 i) → refl
  ; (c0011 i) → refl
  ; (b0012 i) → refl
  ; (c0012 i) → refl
  ; (b1010 i) → refl
  ; (c1010 i) → refl
  ; (b1011 i) → refl
  ; (c1011 i) → refl
  ; (b1012 i) → refl
  ; (c1012 i) → refl
  ; (b0110 i) → refl
  ; (c0110 i) → refl
  ; (b0111 i) → refl
  ; (c0111 i) → refl
  ; (b0112 i) → refl
  ; (c0112 i) → refl
  ; (b1110 i) → refl
  ; (c1110 i) → refl
  ; (b1111 i) → refl
  ; (c1111 i) → refl
  ; (b1112 i) → refl
  ; (c1112 i) → refl
  ; (t00001 i j) → refl
  ; (t00002 i j) → refl
  ; (t00010 i j) → refl
  ; (t00012 i j) → refl
  ; (t00020 i j) → refl
  ; (t00021 i j) → refl
  ; (t10001 i j) → refl
  ; (t10002 i j) → refl
  ; (t10010 i j) → refl
  ; (t10012 i j) → refl
  ; (t10020 i j) → refl
  ; (t10021 i j) → refl
  ; (t01001 i j) → refl
  ; (t01002 i j) → refl
  ; (t01010 i j) → refl
  ; (t01012 i j) → refl
  ; (t01020 i j) → refl
  ; (t01021 i j) → refl
  ; (t11001 i j) → refl
  ; (t11002 i j) → refl
  ; (t11010 i j) → refl
  ; (t11012 i j) → refl
  ; (t11020 i j) → refl
  ; (t11021 i j) → refl
  ; (t00101 i j) → refl
  ; (t00102 i j) → refl
  ; (t00110 i j) → refl
  ; (t00112 i j) → refl
  ; (t00120 i j) → refl
  ; (t00121 i j) → refl
  ; (t10101 i j) → refl
  ; (t10102 i j) → refl
  ; (t10110 i j) → refl
  ; (t10112 i j) → refl
  ; (t10120 i j) → refl
  ; (t10121 i j) → refl
  ; (t01101 i j) → refl
  ; (t01102 i j) → refl
  ; (t01110 i j) → refl
  ; (t01112 i j) → refl
  ; (t01120 i j) → refl
  ; (t01121 i j) → refl
  ; (t11101 i j) → refl
  ; (t11102 i j) → refl
  ; (t11110 i j) → refl
  ; (t11112 i j) → refl
  ; (t11120 i j) → refl
  ; (t11121 i j) → refl
  }

precompose-is-equiv : (Y : Type ℓ) → isEquiv (λ (f : Sphere.S² → Y) → f ∘ collapse)
precompose-is-equiv Y = subst isEquiv (funExt maps-comparison-beta)
  (isoToIsEquiv (maps-comparison-Iso Y))

private
  inverse-collapse : Sphere.S² → NumericFlags
  inverse-collapse = invIsEq (precompose-is-equiv NumericFlags) (idfun NumericFlags)

  collapse-retraction : inverse-collapse ∘ collapse ≡ idfun NumericFlags
  collapse-retraction = secIsEq (precompose-is-equiv NumericFlags) (idfun NumericFlags)

  pre-Sphere : (Sphere.S² → Sphere.S²) ≃ (NumericFlags → Sphere.S²)
  pre-Sphere = (λ f → f ∘ collapse) , precompose-is-equiv Sphere.S²

  collapse-section : collapse ∘ inverse-collapse ≡ idfun Sphere.S²
  collapse-section = sym (retEq pre-Sphere (collapse ∘ inverse-collapse))
    ∙ cong (invEq pre-Sphere) (cong (λ f → collapse ∘ f) collapse-retraction)
    ∙ retEq pre-Sphere (idfun Sphere.S²)

numeric-flags-S² : NumericFlags ≃ Sphere.S²
numeric-flags-S² = isoToEquiv
  (iso collapse inverse-collapse (funExt⁻ collapse-section) (funExt⁻ collapse-retraction))

numeric-flags-sphere : NumericFlags ≃ S₊ 2
numeric-flags-sphere = compEquiv numeric-flags-S² S²≃SuspS¹

numeric-flags-sphere-pointed : (NumericFlags , v00) ≃∙ S₊∙ 2
numeric-flags-sphere-pointed = numeric-flags-sphere , refl
