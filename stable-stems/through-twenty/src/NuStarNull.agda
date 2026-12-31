{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuStarNull where

-- The right nullhomotopy in ⟨σ,2σ,ν⟩ at S⁴⁶ comes from the
-- null-Hopf relation. The middle double acts on the source of σ.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import SuspensionComposition using (raise; iterate; module Post)
open import ReadSuspensions using (on-map)
open import HopfWitnesses using (σ; ν; σ₄₆; σ₅₃; ν₆₀)
import StableStems.Range
import MarkedNullHopf
import IndexedSuspensions as I
import EtaStarCone
open ST using (∣_∣₂)
open IsGroupHom

module Cone = EtaStarCone.Level.At σ₄₆ σ₅₃ ν₆₀ using (Right; module Suspended)
private
  a = raise 14 7 4 σ
  b = raise 6 3 15 ν
  p = π'∘∙Hom 62 σ₅₃
  module A = GroupStr (snd (StableStems.Range.Stem.G 10 41))

  abstract
    first : σ₅₃ ≡ raise 18 11 41 a
    first = I.Maps.unpack 59 52 σ₅₃ (raise 18 11 41 a) (I.combine 14 7 4 41 σ)

    second : fst (iterate 21 18 41) ∣ b ∣₂ ≡ ∣ ν₆₀ ∣₂
    second = on-map 21 18 41 b ∙ cong ∣_∣₂ (sym
      (I.Maps.unpack 62 59 ν₆₀ (raise 21 18 41 b) (I.combine 6 3 15 41 ν)))

abstract
  null : ∣ σ₅₃ ∘∙ ν₆₀ ∣₂ ≡ 1π' 63
  null = cong (fst p) (sym second)
    ∙ cong (λ z → fst (π'∘∙Hom 62 z) (fst (iterate 21 18 41) ∣ b ∣₂)) first
    ∙ sym (Post.natural 21 18 11 a 41 ∣ b ∣₂)
    ∙ cong (fst (iterate 21 11 41)) MarkedNullHopf.full
    ∙ pres1 (snd (iterate 21 11 41))

  right : T.∥ Cone.Right ∥₁
  right = Iso.fun ST.PathIdTrunc₀Iso
    (cong ∣_∣₂ (∘∙-assoc σ₅₃ EtaStarCone.two ν₆₀)
      ∙ cong (fst p) (Cone.Suspended.slide (raise 6 3 55 ν) refl)
      ∙ pres· (snd p) ∣ ν₆₀ ∣₂ ∣ ν₆₀ ∣₂
      ∙ cong₂ A._·_ null null ∙ A.·IdR _)
