{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.AntipodeCoordinates where

-- The actual signed antipode is read through the complete numeric cone
-- chart.  The 48 cases below only enumerate its chamber permutation;
-- the mapping-out conclusion keeps the entire untruncated 2-loop.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as P
import SyntheticGeometry.Cellular.ChamberCollection as CC
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.Octahedral.FiniteCoordinates as FC
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.Octahedral.ChamberSpikes as CS
import SyntheticGeometry.Octahedral.ChamberSpikeCoordinates as Chart
import SyntheticGeometry.BS3.TwoPointSymmetry as Two
import SyntheticGeometry.BS3.Octahedral.SignedAntipode as A
import SyntheticGeometry.BS3.Octahedral.MovingSpikes as M

module Standard = A.Signed S.Axis (λ _ → Bool) (λ _ → PT.∣ idEquiv Bool ∣₁)

label : N.Triangle → F.Standard.Triangles
label t = F.label-triangle (N.triangle-to-label t)

abstract
  coordinate-path : N.presentation ≡ F.Standard.presentation
  coordinate-path = N.numeric-presentation-path ∙ F.coordinate-presentation-path

  label-beta : (t : N.Triangle) → subst P.Presentation.Triangle coordinate-path t ≡ label t
  label-beta t = substComposite P.Presentation.Triangle
    N.numeric-presentation-path F.coordinate-presentation-path t
    ∙ cong (subst P.Presentation.Triangle F.coordinate-presentation-path) (N.numeric-chamber-beta t)
    ∙ F.coordinate-chamber-beta (N.triangle-to-label t)

label-inverse-beta : (t : N.Triangle)
  → subst P.Presentation.Triangle (sym coordinate-path) (label t) ≡ t
label-inverse-beta t = cong (subst P.Presentation.Triangle (sym coordinate-path)) (sym (label-beta t))
  ∙ subst⁻Subst P.Presentation.Triangle coordinate-path t

opposite-label : F.TriangleLabel → F.TriangleLabel
opposite-label (F.flag (a , b , c) m s) = F.flag (not a , not b , not c) m s

not-paint : (a b c : Bool) (j : S.Axis)
  → not (F.paint (a , b , c) j) ≡ F.paint (not a , not b , not c) j
not-paint a b c S.x₀ = refl
not-paint a b c S.x₁ = refl
not-paint a b c S.x₂ = refl

flip-label : (t : F.TriangleLabel)
  → Standard.flip-triangle (F.label-triangle t) ≡ F.label-triangle (opposite-label t)
flip-label (F.flag (a , b , c) m s) =
  cong (λ f → (f , m) , FC.other m s)
    (funExt λ j → Two.flip-bool PT.∣ idEquiv Bool ∣₁ (F.paint (a , b , c) j)
      ∙ not-paint a b c j)

opposite : N.Triangle → N.Triangle
opposite N.T-t00001 = N.T-t11101
opposite N.T-t00002 = N.T-t11102
opposite N.T-t00010 = N.T-t11110
opposite N.T-t00012 = N.T-t11112
opposite N.T-t00020 = N.T-t11120
opposite N.T-t00021 = N.T-t11121
opposite N.T-t10001 = N.T-t01101
opposite N.T-t10002 = N.T-t01102
opposite N.T-t10010 = N.T-t01110
opposite N.T-t10012 = N.T-t01112
opposite N.T-t10020 = N.T-t01120
opposite N.T-t10021 = N.T-t01121
opposite N.T-t01001 = N.T-t10101
opposite N.T-t01002 = N.T-t10102
opposite N.T-t01010 = N.T-t10110
opposite N.T-t01012 = N.T-t10112
opposite N.T-t01020 = N.T-t10120
opposite N.T-t01021 = N.T-t10121
opposite N.T-t11001 = N.T-t00101
opposite N.T-t11002 = N.T-t00102
opposite N.T-t11010 = N.T-t00110
opposite N.T-t11012 = N.T-t00112
opposite N.T-t11020 = N.T-t00120
opposite N.T-t11021 = N.T-t00121
opposite N.T-t00101 = N.T-t11001
opposite N.T-t00102 = N.T-t11002
opposite N.T-t00110 = N.T-t11010
opposite N.T-t00112 = N.T-t11012
opposite N.T-t00120 = N.T-t11020
opposite N.T-t00121 = N.T-t11021
opposite N.T-t10101 = N.T-t01001
opposite N.T-t10102 = N.T-t01002
opposite N.T-t10110 = N.T-t01010
opposite N.T-t10112 = N.T-t01012
opposite N.T-t10120 = N.T-t01020
opposite N.T-t10121 = N.T-t01021
opposite N.T-t01101 = N.T-t10001
opposite N.T-t01102 = N.T-t10002
opposite N.T-t01110 = N.T-t10010
opposite N.T-t01112 = N.T-t10012
opposite N.T-t01120 = N.T-t10020
opposite N.T-t01121 = N.T-t10021
opposite N.T-t11101 = N.T-t00001
opposite N.T-t11102 = N.T-t00002
opposite N.T-t11110 = N.T-t00010
opposite N.T-t11112 = N.T-t00012
opposite N.T-t11120 = N.T-t00020
opposite N.T-t11121 = N.T-t00021

opposite-coordinate : (t : N.Triangle)
  → N.triangle-to-label (opposite t) ≡ opposite-label (N.triangle-to-label t)
opposite-coordinate N.T-t00001 = refl
opposite-coordinate N.T-t00002 = refl
opposite-coordinate N.T-t00010 = refl
opposite-coordinate N.T-t00012 = refl
opposite-coordinate N.T-t00020 = refl
opposite-coordinate N.T-t00021 = refl
opposite-coordinate N.T-t10001 = refl
opposite-coordinate N.T-t10002 = refl
opposite-coordinate N.T-t10010 = refl
opposite-coordinate N.T-t10012 = refl
opposite-coordinate N.T-t10020 = refl
opposite-coordinate N.T-t10021 = refl
opposite-coordinate N.T-t01001 = refl
opposite-coordinate N.T-t01002 = refl
opposite-coordinate N.T-t01010 = refl
opposite-coordinate N.T-t01012 = refl
opposite-coordinate N.T-t01020 = refl
opposite-coordinate N.T-t01021 = refl
opposite-coordinate N.T-t11001 = refl
opposite-coordinate N.T-t11002 = refl
opposite-coordinate N.T-t11010 = refl
opposite-coordinate N.T-t11012 = refl
opposite-coordinate N.T-t11020 = refl
opposite-coordinate N.T-t11021 = refl
opposite-coordinate N.T-t00101 = refl
opposite-coordinate N.T-t00102 = refl
opposite-coordinate N.T-t00110 = refl
opposite-coordinate N.T-t00112 = refl
opposite-coordinate N.T-t00120 = refl
opposite-coordinate N.T-t00121 = refl
opposite-coordinate N.T-t10101 = refl
opposite-coordinate N.T-t10102 = refl
opposite-coordinate N.T-t10110 = refl
opposite-coordinate N.T-t10112 = refl
opposite-coordinate N.T-t10120 = refl
opposite-coordinate N.T-t10121 = refl
opposite-coordinate N.T-t01101 = refl
opposite-coordinate N.T-t01102 = refl
opposite-coordinate N.T-t01110 = refl
opposite-coordinate N.T-t01112 = refl
opposite-coordinate N.T-t01120 = refl
opposite-coordinate N.T-t01121 = refl
opposite-coordinate N.T-t11101 = refl
opposite-coordinate N.T-t11102 = refl
opposite-coordinate N.T-t11110 = refl
opposite-coordinate N.T-t11112 = refl
opposite-coordinate N.T-t11120 = refl
opposite-coordinate N.T-t11121 = refl

flip-numeric : (t : N.Triangle) → Standard.flip-triangle (label t) ≡ label (opposite t)
flip-numeric t = flip-label (N.triangle-to-label t)
  ∙ cong F.label-triangle (sym (opposite-coordinate t))

reversal-path : F.Standard.presentation ≡ F.Standard.presentation
reversal-path = cong (F.Signed.presentation S.Axis) Standard.reversal

numeric-reversal : N.presentation ≡ N.presentation
numeric-reversal = (coordinate-path ∙ reversal-path) ∙ sym coordinate-path

antipode : N.NumericCone → N.NumericCone
antipode = subst P.Realization numeric-reversal

chamber-antipode : (t : N.Triangle)
  → subst P.Presentation.Triangle numeric-reversal t ≡ opposite t
chamber-antipode t = substComposite P.Presentation.Triangle
    (coordinate-path ∙ reversal-path) (sym coordinate-path) t
  ∙ cong (subst P.Presentation.Triangle (sym coordinate-path))
      (substComposite P.Presentation.Triangle coordinate-path reversal-path t
        ∙ cong (subst P.Presentation.Triangle reversal-path) (label-beta t)
        ∙ fromPathP (Standard.triangle-along (label t)) ∙ flip-numeric t)
  ∙ label-inverse-beta (opposite t)

coordinate : N.NumericCone → F.Standard.ConeRealization
coordinate = subst P.Realization coordinate-path
uncoordinate : F.Standard.ConeRealization → N.NumericCone
uncoordinate = subst P.Realization (sym coordinate-path)

antipode-coordinate : (x : N.NumericCone)
  → coordinate (antipode x) ≡ Standard.antipode .fst (coordinate x)
antipode-coordinate x = cong coordinate
    (substComposite P.Realization (coordinate-path ∙ reversal-path) (sym coordinate-path) x)
  ∙ substSubst⁻ P.Realization coordinate-path (subst P.Realization (coordinate-path ∙ reversal-path) x)
  ∙ substComposite P.Realization coordinate-path reversal-path x

antipode-uncoordinate : (x : F.Standard.ConeRealization)
  → uncoordinate (Standard.antipode .fst x) ≡ antipode (uncoordinate x)
antipode-uncoordinate x = cong uncoordinate
    (cong (Standard.antipode .fst) (sym (substSubst⁻ P.Realization coordinate-path x))
      ∙ sym (antipode-coordinate (uncoordinate x)))
  ∙ subst⁻Subst P.Realization coordinate-path (antipode (uncoordinate x))

root-select : N.Triangle → Bool
root-select = CC.test D.triangle-discrete N.T-t00001
opposite-select : N.Triangle → Bool
opposite-select = CC.test D.triangle-discrete N.T-t11101

selection-antipode : (t : N.Triangle) → root-select (opposite t) ≡ opposite-select t
selection-antipode N.T-t00001 = refl
selection-antipode N.T-t00002 = refl
selection-antipode N.T-t00010 = refl
selection-antipode N.T-t00012 = refl
selection-antipode N.T-t00020 = refl
selection-antipode N.T-t00021 = refl
selection-antipode N.T-t10001 = refl
selection-antipode N.T-t10002 = refl
selection-antipode N.T-t10010 = refl
selection-antipode N.T-t10012 = refl
selection-antipode N.T-t10020 = refl
selection-antipode N.T-t10021 = refl
selection-antipode N.T-t01001 = refl
selection-antipode N.T-t01002 = refl
selection-antipode N.T-t01010 = refl
selection-antipode N.T-t01012 = refl
selection-antipode N.T-t01020 = refl
selection-antipode N.T-t01021 = refl
selection-antipode N.T-t11001 = refl
selection-antipode N.T-t11002 = refl
selection-antipode N.T-t11010 = refl
selection-antipode N.T-t11012 = refl
selection-antipode N.T-t11020 = refl
selection-antipode N.T-t11021 = refl
selection-antipode N.T-t00101 = refl
selection-antipode N.T-t00102 = refl
selection-antipode N.T-t00110 = refl
selection-antipode N.T-t00112 = refl
selection-antipode N.T-t00120 = refl
selection-antipode N.T-t00121 = refl
selection-antipode N.T-t10101 = refl
selection-antipode N.T-t10102 = refl
selection-antipode N.T-t10110 = refl
selection-antipode N.T-t10112 = refl
selection-antipode N.T-t10120 = refl
selection-antipode N.T-t10121 = refl
selection-antipode N.T-t01101 = refl
selection-antipode N.T-t01102 = refl
selection-antipode N.T-t01110 = refl
selection-antipode N.T-t01112 = refl
selection-antipode N.T-t01120 = refl
selection-antipode N.T-t01121 = refl
selection-antipode N.T-t11101 = refl
selection-antipode N.T-t11102 = refl
selection-antipode N.T-t11110 = refl
selection-antipode N.T-t11112 = refl
selection-antipode N.T-t11120 = refl
selection-antipode N.T-t11121 = refl

module Maps {ℓ : Level} (Y : Type ℓ) where
  Code = M.SphereCode Y
  reverse-code : Code → Code
  reverse-code (y , u) = y , sym u

  numeric : Code → N.NumericCone → Y
  numeric = Chart.Maps.root-spike Y

  abstract
    numeric-antipode : (c : Code) → numeric c ∘ antipode ≡ numeric (reverse-code c)
    numeric-antipode (y , u) = M.spike-change numeric-reversal root-select (y , u)
      ∙ cong (λ s → M.spike N.presentation s (y , u))
        (funExt (λ t → cong root-select (chamber-antipode t) ∙ selection-antipode t))
      ∙ CS.Maps.parity (Y , y) N.T-t11101 u

  standard : Code → F.Standard.ConeRealization → Y
  standard c = numeric c ∘ uncoordinate

  abstract
    standard-antipode : (c : Code)
      → standard c ∘ Standard.antipode .fst ≡ standard (reverse-code c)
    standard-antipode c = funExt λ x → cong (numeric c) (antipode-uncoordinate x)
      ∙ funExt⁻ (numeric-antipode c) (uncoordinate x)
