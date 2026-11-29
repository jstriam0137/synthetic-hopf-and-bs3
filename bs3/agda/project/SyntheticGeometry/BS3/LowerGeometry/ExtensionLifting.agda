{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.LowerGeometry.ExtensionLifting where

-- A specified lift in the target extension is corrected by an actual
-- kernel element so that it comes from the source extension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import SyntheticGeometry.BS3.LowerGeometry.CentralExtensionData
open import SyntheticGeometry.BS3.LowerGeometry.ClassExtensionMorphism

module Lifting {ℓG ℓH ℓX ℓY ℓA ℓB : Level} {G : Group ℓG} {H : Group ℓH}
  {x : ExtensionData G ℓX ℓA} {y : ExtensionData H ℓY ℓB} {j : GroupHom G H}
  (m : ExtensionMap x y j)
  (onto : (g : G .fst) → PT.∥ fiber (proj x .fst) g ∥₁)
  (covers : (v : coeff y .fst) → PT.∥ fiber (map-coeff m .fst) v ∥₁) where
  private
    module G = GroupStr (G .snd)
    module H = GroupStr (H .snd)
    module X = GroupStr (total x .snd)
    module Y = GroupStr (total y .snd)
    module Q = IsGroupHom (proj x .snd)
    module R = IsGroupHom (proj y .snd)
    module P = IsGroupHom (map-total m .snd)

  compatible : (g : G .fst) (v : total y .fst) → proj y .fst v ≡ j .fst g
    → PT.∥ Σ[ u ∈ total x .fst ] (proj x .fst u ≡ g) × (map-total m .fst u ≡ v) ∥₁
  compatible g v same = PT.rec PT.squash₁ start (onto g)
    where
    start : fiber (proj x .fst) g
      → PT.∥ Σ[ u ∈ total x .fst ] (proj x .fst u ≡ g) × (map-total m .fst u ≡ v) ∥₁
    start (u , over) = PT.map correct (covers witness)
      where
      pu = map-total m .fst u
      pu-over : proj y .fst pu ≡ j .fst g
      pu-over = map-proj m u ∙ cong (j .fst) over
      defect = Y._·_ v (Y.inv pu)
      defect-zero : proj y .fst defect ≡ H.1g
      defect-zero = R.pres· v (Y.inv pu)
        ∙ cong₂ H._·_ same (R.presinv pu ∙ cong H.inv pu-over)
        ∙ H.·InvR (j .fst g)
      witness = fiber-at-unit y defect defect-zero .fst
      witness-value = fiber-at-unit y defect defect-zero .snd
      correct : fiber (map-coeff m .fst) witness
        → Σ[ u ∈ total x .fst ] (proj x .fst u ≡ g) × (map-total m .fst u ≡ v)
      correct (a , reaches) = X._·_ (vert x .fst a) u ,
        (Q.pres· (vert x .fst a) u
          ∙ cong₂ G._·_ (over-unit x a) over ∙ G.·IdL g) ,
        (P.pres· (vert x .fst a) u
          ∙ cong (λ d → Y._·_ d pu)
            (map-vert m a ∙ cong (vert y .fst) reaches ∙ witness-value)
          ∙ sym (Y.·Assoc v (Y.inv pu) pu)
          ∙ cong (Y._·_ v) (Y.·InvL pu) ∙ Y.·IdR v)
