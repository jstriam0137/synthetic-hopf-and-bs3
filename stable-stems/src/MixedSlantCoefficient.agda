{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MixedSlantCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn.Base using (S₊)
import Cubical.HITs.Truncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupIso; GroupIso→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
import Cubical.ZCohomology.Groups.SphereProduct as P
import MixedSlant as S

sphere-class : coHom 2 (S₊ 2)
sphere-class = ST.∣ T.∣_∣ₕ ∣₂

product-class : coHom 4 (S₊ 2 × S₊ 2)
product-class = P.H²-S²×S²-genₗ ⌣ P.H²-S²×S²-genᵣ

private
  G = coHomGr 4 (S₊ 2 × S₊ 2)
  H = coHomGr 2 (S₊ 2)
  abstract
    read : GroupHom G H
    read = Iso.inv (fst P.H²-S²≅H⁴-S²×S²) , snd (invGroupIso P.H²-S²≅H⁴-S²×S²)
    reads : (u : fst G) → fst read u ≡ Iso.inv (fst P.H²-S²≅H⁴-S²×S²) u
    reads u = refl
  read-generator : fst read product-class ≡ sphere-class
  read-generator = reads product-class ∙ cong (Iso.inv (fst P.H²-S²≅H⁴-S²×S²))
    (sym P.H²-S²≅H⁴-S²×S²⌣) ∙ Iso.ret (fst P.H²-S²≅H⁴-S²×S²) sphere-class

module On (φ : typ S.L → coHomK 4) (f : S₊ 2 × S₊ 2 → typ S.L) where
  top : fst G
  top = ST.∣ (λ z → φ (f (snd z , fst z))) ∣₂
  bottom : fst H
  bottom = ST.∣ (λ a → S.slantClass φ (S.mixedVariation f a)) ∣₂

  integer-coefficient : (n : ℤ) → top ≡ n ℤ[ G ]· product-class → bottom ≡ n ℤ[ H ]· sphere-class
  integer-coefficient n p = S.sphere-product-slant φ f ∙ sym (reads top) ∙ cong (fst read) p
    ∙ homPresℤ· read product-class n ∙ cong (n ℤ[ H ]·_) read-generator

  signed-coefficient : (n : ℤ) →
    (top ≡ n ℤ[ G ]· product-class) ⊎ (top ≡ -ₕ (n ℤ[ G ]· product-class)) →
    (bottom ≡ n ℤ[ H ]· sphere-class) ⊎ (bottom ≡ -ₕ (n ℤ[ H ]· sphere-class))
  signed-coefficient n (inl p) = inl (integer-coefficient n p)
  signed-coefficient n (inr p) = inr (S.sphere-product-slant φ f ∙ sym (reads top) ∙ cong (fst read) p
    ∙ IsGroupHom.presinv (snd read) (n ℤ[ G ]· product-class)
    ∙ cong (-ₕ_) (homPresℤ· read product-class n ∙ cong (n ℤ[ H ]·_) read-generator))
