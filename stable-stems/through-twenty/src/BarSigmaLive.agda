{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BarSigmaLive where

-- The leading c₂ reading survives projection to the binary part.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StableTower
open import StableProfiles
open import DivisibleKernel using (Divides; module Split; module Along)
open import DyadicPowers using (module Op)
open import HigherBinary using (module Stem19)
open import NineteenExponent using (A; module P)
open import BarSigmaOrder using (X; InBracket; four)
import BarSigmaAxis
import BinaryCoordinate
import StableTimeline
open ST using (∣_∣₂)
open IsGroupHom

Witness : {G : Group₀} → GroupHom X G → Type
Witness {G} f = Σ[ v ∈ fst X ] InBracket v × (¬ isInKer f v)

module For {G : Group₀} (f : GroupHom X G) (d : Divides f) (t : T₁₂) where
  open StableTimeline.Over t using
    (module B₀; module D₀; module B₁; module D₁; module B₂; module D₂; X₃; o₃; module D₃; h₂)
  f₁ = compGroupHom (B₀.proj 64) f
  f₂ = compGroupHom (B₁.proj 64) f₁
  f₃ = compGroupHom (B₂.proj 64) f₂
  module R = BinaryCoordinate.Positive 63 P3 42 X₃ o₃ (o₃ (9 , tt)) (D₃.null (9 , tt))
  abstract
    d₁ : Divides f₁
    d₁ = Along.ascend (B₀.proj 64) f d (D₀.doubled 63) (D₀.vacant 64 tt)
    d₂ : Divides f₂
    d₂ = Along.ascend (B₁.proj 64) f₁ d₁ (D₁.doubled 63) (D₁.vacant 64 tt)
    d₃ : Divides f₃
    d₃ = Along.ascend (B₂.proj 64) f₂ d₂ (D₂.doubled 63) (D₂.vacant 64 tt)

    sees : (x : π' 65 X₃) → isInKer f₃ x → isInKer R.r x
    sees x z = T.rec (ST.squash₂ _ _) (λ { (v , _ , e) →
      cong (fst R.r) (sym e) ∙ R.double v }) (d₃ x z)

    survives : T.∥ Witness f ∥₁
    survives = T.map (λ { (v , nz , m) → ∣ BarSigmaAxis.Over.down t v ∣₂ , m ,
      λ h → nz (sees ∣ v ∣₂ (cong (fst f) (cong ∣_∣₂
        (sym (∘∙-assoc B₀.S.projection B₁.S.projection (B₂.S.projection ∘∙ v)))) ∙ h)) })
      (BarSigmaAxis.Over.represent t)

private module D = Split A Stem19.L X P.chart using (divides)

abstract
  divides : Divides P.binary
  divides = D.divides λ x → T.∣ invEq (fst Stem19.twice) x ,
    Σ≡Prop (λ _ → T.squash₁) (cong fst (secEq (fst Stem19.twice) x)) ∣₁

  survives : T.∥ Witness P.binary ∥₁
  survives = T.rec T.squash₁ (For.survives P.binary divides) exists₁₂
