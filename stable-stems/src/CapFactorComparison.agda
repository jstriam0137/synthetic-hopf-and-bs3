{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module CapFactorComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; -π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

module ForFibre (F : Pointed₀) where
  private G = π'Gr 5 F
  ThroughFour : fst G → Type₀
  ThroughFour c = PT.∥ Σ[ b ∈ (S₊∙ 6 →∙ S₊∙ 4) ] Σ[ a ∈ (S₊∙ 4 →∙ F) ]
    (c ≡ ST.∣ a ∘∙ b ∣₂) ∥₁

  inverse-factor : (c : fst G) → ThroughFour c → ThroughFour (-π' 5 c)
  inverse-factor c = PT.map (λ { (b , a , p) →
    -map b , a , cong (-π' 5) p ∙ sym (IsGroupHom.presinv (snd (π'∘∙Hom 5 a)) ST.∣ b ∣₂) })
    where open import Cubical.Homotopy.Group.Base renaming (-Π to -map)

  signed-factor : (r c : fst G) → (r ≡ c) ⊎ (r ≡ -π' 5 c) → ThroughFour r → ThroughFour c
  signed-factor r c (inl p) = subst ThroughFour p
  signed-factor r c (inr p) f = subst ThroughFour (cong (-π' 5) p ∙ GroupTheory.invInv G c) (inverse-factor r f)

  private module D = GroupTheory G
  inverse : fst G → fst G
  inverse = -π' 5
  SignedEqual : fst G → fst G → Type₀
  SignedEqual x y = (x ≡ y) ⊎ (x ≡ inverse y)

  sign-sym : (x y : fst G) → SignedEqual x y → SignedEqual y x
  sign-sym x y (inl p) = inl (sym p)
  sign-sym x y (inr p) = inr (sym (cong inverse p ∙ D.invInv y))

  sign-trans : (x y z : fst G) → SignedEqual x y → SignedEqual y z → SignedEqual x z
  sign-trans x y z (inl p) (inl q) = inl (p ∙ q)
  sign-trans x y z (inl p) (inr q) = inr (p ∙ q)
  sign-trans x y z (inr p) (inl q) = inr (p ∙ cong inverse q)
  sign-trans x y z (inr p) (inr q) = inl (p ∙ cong inverse q ∙ D.invInv z)
