{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ReducedPowerDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (∙∙lCancel)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import StemSeven.LoopCoefficient using (null-loop)

private
  module CubeCalibration where
    -- For every allowed choice of the additivity homotopy, the first
    -- operation is nonzero. This calibrates the operation on the Euler
    -- class of CP³. It is separate from the remaining Adem identity.
    open import Cubical.Foundations.HLevels
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.GroupStructure
    open import StemSeven.CubeGenerator using (X; dimension; c; survives)
    import StemSeven.CubeGenerator as G
    open import StemSeven.CupBinomial using (cube)
    open import StemSeven.CubeSuspension using (Div)
    open import StemSeven.CubeReduction using (Y; op)
    open import StemSeven.CubeKernel using (exact)

    abstract
      detect : (f : X → coHomK 2) → ST.∣ f ∣₂ ≡ c →
          ((x : X) → fst op (cube (f x) +ₖ cube (f x)) ≡ refl) → ⊥
      detect f p zero = survives (subst (λ a → Div 6 (G.cube a +ₕ G.cube a)) p
          (exact X dimension (λ x → cube (f x) +ₖ cube (f x)) zero))

private
  module ReducedPowerNonzero where
    -- For every allowed choice of the additivity homotopy, the first
    -- operation is nonzero. This calibrates the operation on the Euler
    -- class of CP³. It is separate from the remaining Adem identity.
    open import Cubical.Foundations.HLevels
    open import Cubical.Data.Empty using (⊥; isProp⊥)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.GroupStructure
    open import StemSeven.CubeGenerator using (X; dimension; c; survives)
    import StemSeven.CubeGenerator as G
    open import StemSeven.CupBinomial using (cube)
    open import StemSeven.CubeSuspension using (Div)
    open import StemSeven.CubeReduction using (Y; op)
    open import StemSeven.CubeKernel using (exact)
    open import StemSeven.ReducedPower using (ThreeLaw; module With)
    open import StemSeven.ReducedPowerLoops using (step; module On)

    open CubeCalibration using (detect)

    module For (h : ThreeLaw) where
      open With h
      triple-loop = step 2 (step 3 (step 4 p₅))

      abstract
        generator : (f : X → coHomK 2) → ST.∣ f ∣₂ ≡ c →
          ((x : X) → fst triple-loop (f x) ≡ refl) → ⊥
        generator f p z = detect f p (λ x → sym (On.value h (f x)) ∙ z x)

        nonzero₂ : ((x : coHomK 2) → fst triple-loop x ≡ refl) → ⊥
        nonzero₂ z = ST.elim {B = λ a → a ≡ c → ⊥}
          (λ _ → isProp→isSet (isPropΠ (λ _ → isProp⊥)))
          (λ f p → generator f p (λ x → z (f x))) c refl

-- Detection of the constructed operation itself in degrees four
-- and five. The separate test for its fibre is still required.
open import Cubical.Data.Empty using (⊥)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import StemSeven.CubeReduction using (Y)
open import StemSeven.ReducedPowerTest using (φ; ThreeLaw; module With; step)

private
  abstract
    lower-op : (n : ℕ) {T : Pointed₀} (g : coHomK-ptd (suc n) →∙ T)
      (b : typ T) → ((x : coHomK (suc n)) → fst g x ≡ b) →
      (x : coHomK n) → fst (step n g) x ≡ refl
    lower-op n g b eq x = cong (λ p → sym (snd g) ∙∙ p ∙∙ snd g)
      (null-loop (fst g) b eq (0ₖ (suc n)) (Kn→ΩKn+1 n x)) ∙ ∙∙lCancel (snd g)

  module Raise (T : Pointed₀) (f : coHomK-ptd 5 →∙ T)
    (nz : ((x : coHomK 2) → fst (step 2 (step 3 (step 4 f))) x ≡ refl) → ⊥) where
    abstract
      four : ((x : coHomK 4) → cong (fst f) (Kn→ΩKn+1 4 x) ≡ refl) → ⊥
      four z = nz (lower-op 2 (step 3 (step 4 f)) refl
        (lower-op 3 (step 4 f) refl (λ x → cong (λ q → sym (snd f) ∙∙ q ∙∙ snd f) (z x)
          ∙ ∙∙lCancel (snd f))))

      five : (b : typ T) → ((x : coHomK 5) → fst f x ≡ b) → ⊥
      five b z = four (λ x → null-loop (fst f) b z (0ₖ 5) (Kn→ΩKn+1 4 x))

module For (h : ThreeLaw) where
  open With h
  open ReducedPowerNonzero.For h public
  private module D = Raise Y p₅ nonzero₂

  abstract
    nonzero₄ : ((x : coHomK 4) → φ h x ≡ refl) → ⊥
    nonzero₄ = D.four

    nonconstant : (b : typ Y) → ((x : coHomK 5) → operation x ≡ b) → ⊥
    nonconstant = D.five
