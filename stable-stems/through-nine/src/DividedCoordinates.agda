{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DividedCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
open import Cubical.Data.Nat using (module PlusBis)
open import Cubical.ZCohomology.Gysin using (module g-base; genFunSpace)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn)
open import CohomologyCoordinates
open import WordClasses
open import FiveVanish using (connected₂; connected₄)
import CoefficientShift as Shift
import JamesThreeLetterProduct as P
import StemSeven.JamesPowers as Q
import StemSeven.WordCoordinates as Three
import StemSeven.JamesProduct as R
import StemSeven.LoopPower as L
import FiveClasses as Five
open PlusBis

-- The pointed version of the cup equivalence used in the Gysin sequence.
cup : (d n : ℕ) → coHomK-ptd n ≃∙ (S₊∙ d →∙ coHomK-ptd (d +' n) ∙)
fst (cup d n) = g-base.G d n , g-base.isEquivG d n
snd (cup d n) = →∙Homogeneous≡ (isHomogeneousKn (d +' n))
  (funExt λ x → ⌣ₖ-0ₖ d n (fst (genFunSpace d) x))

module On (A : AbGroup ℓ-zero) where
  private
    two : Coordinates 2 P.linear (EM∙ A 2)
    two = First.linear A 1 connected₂ P.linear (λ _ _ → refl)

    four : Coordinates 4 P.quadratic (EM∙ A 4)
    four = Step.raise A 1 0 P.linear P.quadratic (Shift.On.shift 2 0 A (cup 2 2))
      (Shift.On.shifts 2 0 A (cup 2 2)) (λ f w x → With.At.add A 3 f _ _) two

    six : Coordinates 6 P.cubic (EM∙ A 6)
    six = Step.raise A 1 2 P.quadratic P.cubic (Shift.On.shift 2 2 A (cup 2 4))
      (Shift.On.shifts 2 2 A (cup 2 4)) (λ f w x → With.At.add A 5 f _ _) four

    eight : Coordinates 8 Q.quartic (EM∙ A 8)
    eight = Step.raise A 1 4 P.cubic Q.quartic (Shift.On.shift 2 4 A (cup 2 6))
      (Shift.On.shifts 2 4 A (cup 2 6)) (λ f w x → With.At.add A 7 f _ _) six

    ten : Coordinates 10 Q.quintic (EM∙ A 10)
    ten = Step.raise A 1 6 Q.quartic Q.quintic (Shift.On.shift 2 6 A (cup 2 8))
      (Shift.On.shifts 2 6 A (cup 2 8)) (λ f w x → With.At.add A 9 f _ _) eight

    v₁ : Coordinates 4 R.linear (EM∙ A 4)
    v₁ = First.linear A 3 connected₄ R.linear (λ _ _ → refl)

    v₂ : Coordinates 8 R.quadratic (EM∙ A 8)
    v₂ = Step.raise A 3 2 R.linear R.quadratic (Shift.On.shift 4 2 A (cup 4 4))
      (Shift.On.shifts 4 2 A (cup 4 4)) (λ f w x → With.At.add A 7 f _ _) v₁

  abstract
    U₄ : Coordinates 4 (P.quadratic ∘ fst Three.encode) (EM∙ A 4)
    U₄ = transport-coordinates Three.encode 4 P.quadratic (EM∙ A 4) four

    U₆ : Coordinates 6 (P.cubic ∘ fst Three.encode) (EM∙ A 6)
    U₆ = transport-coordinates Three.encode 6 P.cubic (EM∙ A 6) six

    U₈ : Coordinates 8 (Q.quartic ∘ fst Three.encode) (EM∙ A 8)
    U₈ = transport-coordinates Three.encode 8 Q.quartic (EM∙ A 8) eight

    U₁₀ : Coordinates 10 (Q.quintic ∘ fst Three.encode) (EM∙ A 10)
    U₁₀ = transport-coordinates Three.encode 10 Q.quintic (EM∙ A 10) ten

    V₄ : Coordinates 4 L.linear (EM∙ A 4)
    V₄ = subst (λ c → Coordinates 4 c (EM∙ A 4)) (sym Five.linear)
      (transport-coordinates Five.encode 4 R.linear (EM∙ A 4) v₁)

    V₈ : Coordinates 8 L.quadratic (EM∙ A 8)
    V₈ = subst (λ c → Coordinates 8 c (EM∙ A 8)) (sym Five.quadratic)
      (transport-coordinates Five.encode 8 R.quadratic (EM∙ A 8) v₂)
