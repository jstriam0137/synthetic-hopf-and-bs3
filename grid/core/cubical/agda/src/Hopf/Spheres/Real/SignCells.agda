{-# OPTIONS --safe --cubical #-}
module Hopf.Spheres.Real.SignCells where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData as F
import Cubical.Data.Int.Order as Z
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Relation.Nullary using (yes; no)
open import Hopf.Spheres.Index using (real)
open import Hopf.Geometry.GridCells
open import Hopf.Geometry.GridBoxes
open import Hopf.Geometry.GridLabels
open import Hopf.Geometry.GridBoundary using (Boundary)
import Hopf.Geometry.GridMultiplicationData as Data
import Hopf.Homotopy.RealSign as Sign

module D = Data.Construction real
side : Bool → Side
side true = high
side false = low

poleCell : Bool → D.Grid
poleCell x = vertex (endpoint 128 (side x)) ∷ []

corner : Bool → Bool → D.AmbientInput
corner x y = poleCell x , poleCell y

poleBoundary : (x : Bool) → Boundary (poleCell x)
poleBoundary x = PT.∣ F.zero , side x , refl ∣₁

valid : (x y : Bool) → D.ValidInput (corner x y)
valid x y = poleBoundary x , poleBoundary y

productSign : (x y : Bool) →
  active (D.ambient-labels (corner x y)) F.zero (side (Sign.real-multiply x y))
productSign true  true  b c = Z.zero-<sucPos {l = 4095}
productSign true  false b c = Z.negsuc<-zero {k = 4095}
productSign false true  b c = Z.negsuc<-zero {k = 4095}
productSign false false b c = Z.zero-<sucPos {l = 4095}

activeMode : ∀ {n} (L : AxisLabels n) (i : F.Fin n) (s : Side) →
  active L i s → chosen-mode L i ≡ pin s
activeMode L i high k with active-dec L i high | active-dec L i low
... | yes h | _ = refl
... | no absent | _ = Empty.rec (absent k)
activeMode L i low k with active-dec L i high | active-dec L i low
... | yes h | _ = Empty.rec (opposed L i k h)
... | no _ | yes l = refl
... | no _ | no absent = Empty.rec (absent k)

outputCode : (x y : Bool) → chosen-mode (D.ambient-labels (corner x y)) F.zero
  ≡ pin (side (Sign.real-multiply x y))
outputCode x y = activeMode (D.ambient-labels (corner x y)) F.zero _
  (productSign x y)

outputMember : (x y : Bool) → Member (D.ambient-output-box (corner x y))
  (poleCell (Sign.real-multiply x y))
outputMember x y = rectangle-to-box (chosen-mode (D.ambient-labels (corner x y)))
  (poleCell (Sign.real-multiply x y)) λ { F.zero →
  subst (λ m → ModeMember m (vertex (endpoint 128 (side (Sign.real-multiply x y)))))
    (sym (outputCode x y)) refl }

outputFacet : (x y : Bool) (p : D.Grid) → Member (D.ambient-output-box (corner x y)) p →
  Facet F.zero (side (Sign.real-multiply x y)) p
outputFacet x y p h = box-to-labels (D.ambient-labels (corner x y)) p h
  F.zero _ (productSign x y)
