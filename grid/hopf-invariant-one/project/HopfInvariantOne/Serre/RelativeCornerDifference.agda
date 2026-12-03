{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.RelativeCornerDifference where

-- Actual next-relative LES image of the loop comparing the two smash arms.
-- The projection here is essential: no splitting in the absolute cover.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.LoopPointwiseHomotopy using (map-compose; map-compose-path)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
import HopfInvariantOne.Geometry.FiberNullDifference as Change
import HopfInvariantOne.Serre.WhiteheadRelativeCorner as Corner
import HopfInvariantOne.Serre.SmashCornerNulls as Arms

module Construction {ℓ : Level} (A B C : Pointed ℓ) (μ : (A ⋀∙ B) →∙ C)
  (p₀ p₁ q₀ q₁ : ℕ) (p-range : p₀ ≤ p₁) (q-range : q₀ ≤ q₁)
  (k₀ k₁ : ℕ) (target-range : k₀ ≤ k₁)
  (ambient-bound : k₀ ≤ suc p₀ + suc q₀)
  (left-bound : k₁ ≤ suc p₁ + suc q₀)
  (right-bound : k₁ ≤ suc p₀ + suc q₁)
  (k₂ : ℕ) (next-range : k₁ ≤ k₂) (corner-bound : k₂ ≤ suc p₁ + suc q₁) where

  private
    module W = Corner.Construction A B C μ p₀ p₁ q₀ q₁ p-range q-range k₀ k₁
      target-range ambient-bound left-bound right-bound k₂ next-range corner-bound
    module I = W.I
    module N = Arms.Construction (I.LA.W.Cover (suc p₁)) (I.LB.W.Cover (suc q₁))
      (I.LA.lower (suc p₀) (suc p₁) (suc-≤-suc p-range) .fst)
      (I.LB.lower (suc q₀) (suc q₁) (suc-≤-suc q-range) .fst)
    module D = Change.Construction N.k N.u N.left-null N.right-null

  Source = N.T
  Target = fiber∙ W.drop

  left-arm right-arm comparison-boundary : Source →∙ Target
  left-arm = W.Induced.on-fiber ∘∙ D.left-lift
  right-arm = W.Induced.on-fiber ∘∙ D.right-lift
  comparison-boundary = boundary W.drop ∘∙ (Ω→ I.relative-pairing ∘∙ N.comparison)

  module At (n : ℕ) (x : πAb n Source .fst) where
    module G = AbGroupStr (πAb n Target .snd)
    left-value = πAbMap n left-arm .fst x
    right-value = πAbMap n right-arm .fst x
    boundary-value = πAbMap n comparison-boundary .fst x

    private
      U = W.Induced.on-fiber
      z = πAbMap n N.comparison .fst x
      boundary-change : πAbMap n U .fst (πAbMap n (boundary N.k) .fst z) ≡ boundary-value
      boundary-change = map-compose-path n U (boundary N.k)
        (boundary W.drop ∘∙ Ω→ I.relative-pairing) W.relative-boundary-square z
        ∙ map-compose n (boundary W.drop) (Ω→ I.relative-pairing) z
        ∙ cong (πAbMap n (boundary W.drop) .fst)
            (sym (map-compose n (Ω→ I.relative-pairing) N.comparison x))
        ∙ sym (map-compose n (boundary W.drop) (Ω→ I.relative-pairing ∘∙ N.comparison) x)

    formula : right-value ≡ G._+_ left-value boundary-value
    formula = map-compose n U D.right-lift x
      ∙ cong (πAbMap n U .fst) (D.formula n x)
      ∙ IsGroupHom.pres· (πAbMap n U .snd) _ _
      ∙ cong₂ G._+_ (sym (map-compose n U D.left-lift x)) boundary-change

    relative-difference : boundary-value ≡ G._+_ (G.- left-value) right-value
    relative-difference = sym (G.+IdL boundary-value)
      ∙ cong (λ v → G._+_ v boundary-value) (sym (G.+InvL left-value))
      ∙ sym (G.+Assoc (G.- left-value) left-value boundary-value)
      ∙ cong (G._+_ (G.- left-value)) (sym formula)
