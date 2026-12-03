{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.Degree17SelfSmashZero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'Gr≅πGr)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.SmashSquareHomotopyImage as Image
import HopfInvariantOne.Geometry.Degree17SelfSmashArrows as Ar
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as R
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

module At (α : S₊∙ 37 →∙ S₊∙ 30) where
  private
    module S = Ar.At α using (upper; lower; self; compose)
    module M = Image.Construction 36 29 α 18 15 refl refl using (pointed-image)
    module H = GroupStr (π'Gr 73 (S₊∙ 60) .snd)
    module G = AbGroupStr (πAb 72 (S₊∙ 60) .snd)
    y = ST.∣ (α ⋀→∙ α) ∘∙ ≃∙map (invEquiv∙ (Ar.orient 37 37)) ∣₂
    h = π'∘∙Hom 73 (≃∙map (Ar.orient 30 30))
    e = π'Gr≅πGr 73 (S₊∙ 60)
    f = S.lower ∘∙ S.upper
    abstract
      raw : H._·_ ST.∣ f ∣₂ ST.∣ f ∣₂ ≡ H.1g
      raw = cong₂ H._·_ (cong ST.∣_∣₂ S.compose) (cong ST.∣_∣₂ S.compose)
        ∙ sym (IsGroupHom.pres· (h .snd) y y)
        ∙ cong (h .fst) (M.pointed-image ST.∣ ≃∙map (invEquiv∙ (Ar.orient 37 37)) ∣₂)
        ∙ IsGroupHom.pres1 (h .snd)
  abstract
    absolute-zero : G._+_ (R.At.cl 72 f) (R.At.cl 72 f) ≡ G.0g
    absolute-zero = sym (IsGroupHom.pres· (e .snd) ST.∣ f ∣₂ ST.∣ f ∣₂)
      ∙ cong (Iso.fun (e .fst)) raw ∙ IsGroupHom.pres1 (e .snd)
