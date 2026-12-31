{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuStarAxis where

-- The class detected by h₂h₄ lifts to an actual stable Toda bracket.
-- Hitting its coordinate cancels the obstruction one stem lower.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (isPropIsInjective)
open import BinaryTowerLES using (V)
open import StableTower
open import StableProfiles using (R2)
open import FiniteBinaryExtensions using (Two)
open import HopfWitnesses using (σ₄₆; σ₅₃; ν₆₀; sigma46; sigma53; nu61)
import AdamsDoubleReadout as Read
import StableTimeline
import EtaStarAxis
import FourteenStable
import NuStarNull
import NuStarRow
import EtaStarCone
import Toda
open ST using (∣_∣₂)

module Bracket = Toda.Triple σ₄₆ (σ₅₃ ∘∙ EtaStarCone.two) ν₆₀ using (InBracket)
module Over (t : T₁₂) where
  open StableTimeline.Over t using (t₂; X₀; X₂; o₂; module B₂; module D₂; module R₂′)
  private
    module A = GroupStr (snd (V 59 X₀))
    index : B₂.E.Idx
    index = 9 , tt
    b = o₂ index
    module M = D₂.Single index tt using (onto)
    module R = Read.At 62 using (Hit)
    abstract
      two : Two (V 59 X₀)
      two x = cong (x A.·_) (sym (A.·IdR x)) ∙ FourteenStable.Sphere.twice 30 x

    module K = EtaStarAxis.Compute t σ₄₆ σ₅₃ 2 (12 , refl) (R2 9)
      ν₆₀ sigma46 sigma53 nu61 two using (down; Detected; represent)

  open K public using (down)
  Detected = K.Detected b

  abstract
    represent : T.∥ Detected ∥₁
    represent = K.represent (λ u → NuStarRow.On.leading u σ₅₃ ν₆₀)
      NuStarNull.right b (λ _ → R₂′.incidence (snd t₂) index)

    hit : R.Hit X₂ ∣ b ∣₂
    hit = T.map (λ { (v , nz , _) → v , nz }) represent

    mono : isInjective (B₂.proj 62)
    mono = T.rec (isPropIsInjective (B₂.proj 62))
      (λ { (v , nz) → D₂.injects 62 (M.onto ∣ v ∣₂ nz) }) hit
