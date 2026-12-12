{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesModThreeWeak where

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base

private
  module JamesModThreeLoop where
    -- Looping an operation in degree five yields additivity. The target
    -- connectivity then annihilates the sum of two spherical inputs.
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
    open import Cubical.HITs.Sn using (S₊)
    open import Cubical.Homotopy.Connected
    open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_)
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn→ΩKn+1-hom; Kn→ΩKn+10ₖ)
    open import StemSeven.JamesModThree using (module Nine)
    open import StemSeven.JamesAdemPair using (u)
    open import StemSeven.JamesAdemOperation using (OnPairs)
    open import StemSeven.JamesDimension using (dim-sphere)

    Operation = coHomK 5 → Nine.Z

    module On (f : Operation) where
      V : Type₀
      V = f (0ₖ 5) ≡ f (0ₖ 5)
      φ : coHomK 4 → V
      φ x = cong f (Kn→ΩKn+1 4 x)

      connected : isConnected 9 V
      connected = isConnectedPath 9 Nine.connected _ _
      truncated : isOfHLevel 10 V
      truncated = isOfHLevelPath' 10 Nine.truncated _ _

      abstract
        additive : (x y : coHomK 4) → φ (x +ₖ y) ≡ φ x ∙ φ y
        additive x y = cong (cong f) (Kn→ΩKn+1-hom 4 x y)
          ∙ cong-∙ f (Kn→ΩKn+1 4 x) (Kn→ΩKn+1 4 y)
        zero : φ (0ₖ 4) ≡ refl
        zero = cong (cong f) (Kn→ΩKn+10ₖ 4)
        linear-null : PT.∥ ((a : S₊ 4) → φ (u a) ≡ refl) ∥₁
        linear-null = dim-sphere (λ a → φ (u a) ≡ refl)
          (λ a → isConnectedSubtr 5 3 (isConnectedPath 8 connected _ _))
        on-pairs : PT.∥ OnPairs φ ∥₁
        on-pairs = PT.map (λ h a b → additive (u a) (u b) ∙ cong₂ _∙_ (h a) (h b)
          ∙ sym (rUnit refl) ∙ sym zero) linear-null

private
  module JamesModThreeAdem where
    -- Only two operations and the degree-four identity remain here.
    -- The types in Test have no reference to James stages or stems.
    open import Cubical.Data.Empty using (isProp⊥)
    open import Cubical.Homotopy.Connected using (isConnectedSubtr)
    open import StemSeven.JamesModThree public using (module Nine; module Twelve)
    open import StemSeven.JamesModThree using (level-twelve; signed)
    open JamesModThreeLoop public using (Operation; module On)
    open import StemSeven.JamesModThreeCross using (detects)
    open import StemSeven.JamesAdemCube public using (cube)
    open import StemSeven.JamesAdemCube using (module From)
    open import StemSeven.JamesThirdCell using (Nonzero)

    Identity : (f : Operation) → (On.V f → Twelve.Z) → Type₀
    Identity f g = (x : coHomK 4) → Twelve.ρ (cube x) ≡ g (On.φ f x)

    Test : Type₀
    Test = PT.∥ Σ[ f ∈ Operation ] Σ[ g ∈ (On.V f → Twelve.Z) ] Identity f g ∥₁

    abstract
      from-maps : (f : Operation) (g : On.V f → Twelve.Z) → Identity f g → Nonzero
      from-maps f g = From.nonzero (On.V f) Twelve.Z (isConnectedSubtr 7 2 (On.connected f))
        (On.truncated f) level-twelve (On.φ f) g Twelve.ρ (On.on-pairs f) detects signed

      nonzero : Test → Nonzero
      nonzero test p = PT.rec isProp⊥ (λ { (f , g , eq) → from-maps f g eq p }) test

-- The second operation can be omitted: a coherent nullhomotopy of the
-- reduced cube on the fibre of the first operation already suffices.
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.ZCohomology.GroupStructure using (0ₖ; rUnitₖ)
open JamesModThreeAdem public using (Operation; module Nine; module Twelve; module On; cube)

open import StemSeven.JamesModThree using (level-twelve; signed)
open import StemSeven.JamesModThreeCross using (detects)
open import StemSeven.JamesAdemCube using (double; plus-case; minus-case; zero-cube)
open import StemSeven.JamesAdemOperation using (Consequence; module Use)
open import StemSeven.JamesAdemObstruction using (Detector)
open import StemSeven.JamesThirdCell using (Nonzero)
open Twelve using (ρ)

Null : Operation → Type₀
Null f = (x : coHomK 4) → On.φ f x ≡ refl → ρ (cube x) ≡ ρ (0ₖ 12)

Test : Type₀
Test = PT.∥ Σ[ f ∈ Operation ] Null f ∥₁

private
  dz : ρ (double (0ₖ 12)) ≡ ρ (0ₖ 12)
  dz = cong ρ (rUnitₖ 12 (0ₖ 12))
  d : Detector
  Detector.Y d = Twelve.Z
  Detector.conn d = level-twelve
  Detector.ρ d t = ρ (double t)
  Detector.detect d e = detects (λ p → e p ∙ dz)

  law : (f : Operation) → Null f → Consequence (On.φ f) d
  law f h x y p (inl a) = cong ρ (plus-case x y a) ∙ h x (p ∙ On.zero f) ∙ sym dz
  law f h x y p (inr a) = cong ρ (minus-case x y a)
    ∙ signed (cube x) (h x (p ∙ On.zero f)) ∙ sym dz

abstract
  from-operation : (f : Operation) → Null f → Nonzero
  from-operation f h = Use.nonzero (On.V f) (isConnectedSubtr 7 2 (On.connected f))
    (On.truncated f) (On.φ f) (On.on-pairs f) d (law f h)

  nonzero : Test → Nonzero
  nonzero test p = PT.rec isProp⊥ (λ { (f , h) → from-operation f h p }) test

  from-identity : JamesModThreeAdem.Test → Test
  from-identity = PT.map λ { (f , g , eq) → f , (λ x p → eq x
    ∙ cong g (p ∙ sym (On.zero f)) ∙ sym (eq (0ₖ 4)) ∙ cong ρ zero-cube) }
