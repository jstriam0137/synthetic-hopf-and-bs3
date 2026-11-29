{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.CayleyDicksonDiagram where

-- The actual original suspension-circle product, including its specified
-- mixed diamond, is read by the complete two-variable join diagram.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
import Cubical.HITs.Join as J
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.Join2 as J2
import SyntheticGeometry.BS3.Selected.ProjectedDiamond as P
import SyntheticGeometry.BS3.Selected.CornerDiagram as K
import SyntheticGeometry.BS3.Selected.LongitudeDiagram as L
open import SyntheticGeometry.BS3.Selected.HopfStage
  using (C; C-point; C-connected; C-groupoid; multiply; conjugate; negative;
    QuaternionicSpace; quaternionic-multiply)
import SyntheticGeometry.BS3.Selected.HopfStage as H

module Corners = K.Shape C
module Longitudes = L.Shape C

label-functions : Corners.Labels
label-functions (P.AC , x , y) = multiply x y
label-functions (P.BD , x , y) = multiply (negative y) (conjugate x)
label-functions (P.BC , x , y) = multiply y x
label-functions (P.AD , x , y) = multiply (conjugate x) y

packed-diagram : Corners.Diagram
packed-diagram .fst = label-functions
packed-diagram .snd a b c d = H.Quaternionic.Mixed.square a b c d

computes : (x y : QuaternionicSpace)
  → J2.evaluate (Corners.data-of packed-diagram) x y ≡ quaternionic-multiply x y
computes (J.inl a) (J.inl c) = refl
computes (J.inl a) (J.inr d) = refl
computes (J.inr b) (J.inl c) = refl
computes (J.inr b) (J.inr d) = refl
computes (J.inl a) (J.push c d j) = refl
computes (J.inr b) (J.push c d j) = refl
computes (J.push a b i) (J.inl c) = refl
computes (J.push a b i) (J.inr d) = refl
computes (J.push a b i) (J.push c d j) = refl

module Projection (longitude : C → C → C) where
  read-labels : Corners.Labels → Longitudes.Labels
  read-labels l (P.AC , a , b , c) = longitude (l (P.AC , a , c)) (l (P.BC , b , c))
  read-labels l (P.BD , a , b , d) = longitude (l (P.BD , b , d)) (l (P.AD , a , d))
  read-labels l (P.BC , a , c , d) = longitude (l (P.AC , a , c)) (l (P.AD , a , d))
  read-labels l (P.AD , b , c , d) = longitude (l (P.BD , b , d)) (l (P.BC , b , c))

  read : Corners.Diagram → Longitudes.Diagram
  read u .fst = read-labels (u .fst)
  read u .snd a b c d = P.read-square longitude (Corners.frame u a b c d) .snd

  read-data : (u : Corners.Diagram)
    → J2.postcompose (Corners.data-of u) (P.draw longitude) ≡ Longitudes.data-of (read u)
  read-data u = refl

  cayley-dickson : Longitudes.Diagram
  cayley-dickson = read packed-diagram

  projected-computes : (x y : QuaternionicSpace)
    → J2.evaluate (Longitudes.data-of cayley-dickson) x y
      ≡ P.draw longitude (quaternionic-multiply x y)
  projected-computes x y = cong (λ d → J2.evaluate d x y) (sym (read-data packed-diagram))
    ∙ J2.post-evaluation (Corners.data-of packed-diagram) (P.draw longitude) x y
    ∙ cong (P.draw longitude) (computes x y)
