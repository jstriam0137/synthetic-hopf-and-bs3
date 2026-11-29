{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.BS3.Octahedral.CapCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; Bool≡; _or_)
open import Cubical.Data.Sigma
import Cubical.Data.Sum as Sum
import SyntheticGeometry.Cellular.FlagPresentation as P
open import SyntheticGeometry.Cellular.FlagSubcomplex
open import SyntheticGeometry.BS3.Cellular.SubcomplexTransport
open import SyntheticGeometry.Octahedral.SignedFlags using (Axis; x₀; x₁; x₂)
open import SyntheticGeometry.Octahedral.FiniteCoordinates using (other; neq₀₁; neq₀₂)
import SyntheticGeometry.Octahedral.FlagCoordinates as F
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.BS3.Octahedral.Caps.AxisPlus.Subcomplex as AP
import SyntheticGeometry.BS3.Octahedral.Caps.AxisMinus.Subcomplex as AM
import SyntheticGeometry.BS3.Octahedral.Caps.DiagonalPlus.Subcomplex as DP
import SyntheticGeometry.BS3.Octahedral.Caps.DiagonalMinus.Subcomplex as DM

-- These are the original closed hemispheres: a mixed simplex is on
-- both closed sides; a monochromatic simplex belongs to its own side.
axis-keep : Bool → P.Presentation.Vertex F.Standard.presentation → Bool
axis-keep s (Sum.inl (x₀ , b)) = Bool≡ b s
axis-keep s (Sum.inl (x₁ , b)) = true
axis-keep s (Sum.inl (x₂ , b)) = true
axis-keep s (Sum.inr (Sum.inl (x₀ , w))) = true
axis-keep s (Sum.inr (Sum.inl (x₁ , w))) = Bool≡ (w (x₀ , neq₀₁)) s
axis-keep s (Sum.inr (Sum.inl (x₂ , w))) = Bool≡ (w (x₀ , neq₀₂)) s
axis-keep s (Sum.inr (Sum.inr f)) = Bool≡ (f x₀) s

diagonal-keep : Bool → P.Presentation.Vertex F.Standard.presentation → Bool
diagonal-keep s (Sum.inl (j , b)) = Bool≡ b s
diagonal-keep s (Sum.inr (Sum.inl (m , w))) = Bool≡ (w (other m false)) s or Bool≡ (w (other m true)) s
diagonal-keep s (Sum.inr (Sum.inr f)) = Bool≡ (f x₀) s or (Bool≡ (f x₁) s or Bool≡ (f x₂) s)

module Transfer (k : N.Vertex → Bool)
  (target : P.Presentation.Vertex F.Standard.presentation → Bool)
  (natural : (v : N.Vertex) → k v ≡ target (F.label-vertex (N.vertex-to-label v))) where

  numeric-standard-subcomplex :
    Subcomplex.Realization N.presentation k ≃ Subcomplex.Realization F.Standard.presentation target
  numeric-standard-subcomplex = compEquiv
    (subcomplex-equiv N.numeric-relabelling N.set-vertices k (target ∘ F.label-vertex) natural)
    (subcomplex-equiv F.coordinate-relabelling F.set-vertex-labels (target ∘ F.label-vertex) target (λ _ → refl))

  contract : isContr (Subcomplex.Realization N.presentation k)
    → isContr (Subcomplex.Realization F.Standard.presentation target)
  contract = isOfHLevelRespectEquiv 0 numeric-standard-subcomplex

axis-plus-labels : (v : N.Vertex) → AP.keep v ≡ axis-keep true (F.label-vertex (N.vertex-to-label v))
axis-plus-labels N.V-v00 = refl
axis-plus-labels N.V-v01 = refl
axis-plus-labels N.V-v10 = refl
axis-plus-labels N.V-v11 = refl
axis-plus-labels N.V-v20 = refl
axis-plus-labels N.V-v21 = refl
axis-plus-labels N.V-e000 = refl
axis-plus-labels N.V-e001 = refl
axis-plus-labels N.V-e010 = refl
axis-plus-labels N.V-e011 = refl
axis-plus-labels N.V-e100 = refl
axis-plus-labels N.V-e101 = refl
axis-plus-labels N.V-e110 = refl
axis-plus-labels N.V-e111 = refl
axis-plus-labels N.V-e200 = refl
axis-plus-labels N.V-e201 = refl
axis-plus-labels N.V-e210 = refl
axis-plus-labels N.V-e211 = refl
axis-plus-labels N.V-f000 = refl
axis-plus-labels N.V-f100 = refl
axis-plus-labels N.V-f010 = refl
axis-plus-labels N.V-f110 = refl
axis-plus-labels N.V-f001 = refl
axis-plus-labels N.V-f101 = refl
axis-plus-labels N.V-f011 = refl
axis-plus-labels N.V-f111 = refl

axis-minus-labels : (v : N.Vertex) → AM.keep v ≡ axis-keep false (F.label-vertex (N.vertex-to-label v))
axis-minus-labels N.V-v00 = refl
axis-minus-labels N.V-v01 = refl
axis-minus-labels N.V-v10 = refl
axis-minus-labels N.V-v11 = refl
axis-minus-labels N.V-v20 = refl
axis-minus-labels N.V-v21 = refl
axis-minus-labels N.V-e000 = refl
axis-minus-labels N.V-e001 = refl
axis-minus-labels N.V-e010 = refl
axis-minus-labels N.V-e011 = refl
axis-minus-labels N.V-e100 = refl
axis-minus-labels N.V-e101 = refl
axis-minus-labels N.V-e110 = refl
axis-minus-labels N.V-e111 = refl
axis-minus-labels N.V-e200 = refl
axis-minus-labels N.V-e201 = refl
axis-minus-labels N.V-e210 = refl
axis-minus-labels N.V-e211 = refl
axis-minus-labels N.V-f000 = refl
axis-minus-labels N.V-f100 = refl
axis-minus-labels N.V-f010 = refl
axis-minus-labels N.V-f110 = refl
axis-minus-labels N.V-f001 = refl
axis-minus-labels N.V-f101 = refl
axis-minus-labels N.V-f011 = refl
axis-minus-labels N.V-f111 = refl

diagonal-plus-labels : (v : N.Vertex) → DP.keep v ≡ diagonal-keep true (F.label-vertex (N.vertex-to-label v))
diagonal-plus-labels N.V-v00 = refl
diagonal-plus-labels N.V-v01 = refl
diagonal-plus-labels N.V-v10 = refl
diagonal-plus-labels N.V-v11 = refl
diagonal-plus-labels N.V-v20 = refl
diagonal-plus-labels N.V-v21 = refl
diagonal-plus-labels N.V-e000 = refl
diagonal-plus-labels N.V-e001 = refl
diagonal-plus-labels N.V-e010 = refl
diagonal-plus-labels N.V-e011 = refl
diagonal-plus-labels N.V-e100 = refl
diagonal-plus-labels N.V-e101 = refl
diagonal-plus-labels N.V-e110 = refl
diagonal-plus-labels N.V-e111 = refl
diagonal-plus-labels N.V-e200 = refl
diagonal-plus-labels N.V-e201 = refl
diagonal-plus-labels N.V-e210 = refl
diagonal-plus-labels N.V-e211 = refl
diagonal-plus-labels N.V-f000 = refl
diagonal-plus-labels N.V-f100 = refl
diagonal-plus-labels N.V-f010 = refl
diagonal-plus-labels N.V-f110 = refl
diagonal-plus-labels N.V-f001 = refl
diagonal-plus-labels N.V-f101 = refl
diagonal-plus-labels N.V-f011 = refl
diagonal-plus-labels N.V-f111 = refl

diagonal-minus-labels : (v : N.Vertex) → DM.keep v ≡ diagonal-keep false (F.label-vertex (N.vertex-to-label v))
diagonal-minus-labels N.V-v00 = refl
diagonal-minus-labels N.V-v01 = refl
diagonal-minus-labels N.V-v10 = refl
diagonal-minus-labels N.V-v11 = refl
diagonal-minus-labels N.V-v20 = refl
diagonal-minus-labels N.V-v21 = refl
diagonal-minus-labels N.V-e000 = refl
diagonal-minus-labels N.V-e001 = refl
diagonal-minus-labels N.V-e010 = refl
diagonal-minus-labels N.V-e011 = refl
diagonal-minus-labels N.V-e100 = refl
diagonal-minus-labels N.V-e101 = refl
diagonal-minus-labels N.V-e110 = refl
diagonal-minus-labels N.V-e111 = refl
diagonal-minus-labels N.V-e200 = refl
diagonal-minus-labels N.V-e201 = refl
diagonal-minus-labels N.V-e210 = refl
diagonal-minus-labels N.V-e211 = refl
diagonal-minus-labels N.V-f000 = refl
diagonal-minus-labels N.V-f100 = refl
diagonal-minus-labels N.V-f010 = refl
diagonal-minus-labels N.V-f110 = refl
diagonal-minus-labels N.V-f001 = refl
diagonal-minus-labels N.V-f101 = refl
diagonal-minus-labels N.V-f011 = refl
diagonal-minus-labels N.V-f111 = refl

axis-cap-contractible : (s : Bool) → isContr (Subcomplex.Realization F.Standard.presentation (axis-keep s))
axis-cap-contractible true = Transfer.contract AP.keep (axis-keep true) axis-plus-labels AP.closed-cap-contractible
axis-cap-contractible false = Transfer.contract AM.keep (axis-keep false) axis-minus-labels AM.closed-cap-contractible

diagonal-cap-contractible : (s : Bool) → isContr (Subcomplex.Realization F.Standard.presentation (diagonal-keep s))
diagonal-cap-contractible true = Transfer.contract DP.keep (diagonal-keep true) diagonal-plus-labels DP.closed-cap-contractible
diagonal-cap-contractible false = Transfer.contract DM.keep (diagonal-keep false) diagonal-minus-labels DM.closed-cap-contractible
