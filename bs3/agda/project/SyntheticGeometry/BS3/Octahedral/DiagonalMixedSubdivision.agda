{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Octahedral.DiagonalMixedSubdivision where
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.SignedFlags as S
import SyntheticGeometry.BS3.Octahedral.DiagonalMixed as M
import SyntheticGeometry.BS3.Octahedral.DiagonalEquator as E
import SyntheticGeometry.BS3.Octahedral.DiagonalPolar as P
open import SyntheticGeometry.BS3.Octahedral.FiniteDecision
open import SyntheticGeometry.BS3.Octahedral.FiniteShapes
open import SyntheticGeometry.BS3.Octahedral.SignedShapeFacts 

abstract
  subdivision : (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
    (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁)
    → M.Model.Polygon A Side L (λ j → fst (k j)) ≃ P.Chart.Equator A Side L k shapes sides
  subdivision A Side L k shapes sides = compEquiv
    (invEquiv (M.Compare.equivalence A Side L (axes-counted shapes) (shape-inhabited shapes)
      (others-counted shapes) (others-inhabited shapes) (two-discrete sides) (λ j → fst (k j))))
    (E.Chart.subdivision A Side L k shapes sides)

  subdivision-readback : (A Side : Type) (L : A → Type) (k : (j : A) → L j ≃ Side)
    (shapes : PT.∥ A ≃ S.Axis ∥₁) (sides : PT.∥ Side ≃ Bool ∥₁)
    (x : M.Model.Polygon A Side L (λ j → fst (k j)))
    → subdivision A Side L k shapes sides .fst x
      ≡ E.Chart.subdivision A Side L k shapes sides .fst
        (invEq (M.Compare.equivalence A Side L (axes-counted shapes) (shape-inhabited shapes)
          (others-counted shapes) (others-inhabited shapes) (two-discrete sides) (λ j → fst (k j))) x)
  subdivision-readback A Side L k shapes sides x = refl
