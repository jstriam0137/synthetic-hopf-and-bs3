{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeCalibrationTests where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; Sq⁺∙)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open IsGroupHom
open import ProbeCalibratedBasis

open import ProbeCalibrationClasses
open import ProbeCalibrationAxes using (from₃; fromᵥ; fromχ)
open import ProbeEquationReadings using (module Selector)
open import SteenrodCoefficient using (module Window)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)

-- Each restriction determines a row of ten bits. Compute them uniformly
-- in the weight so that the ten dual functionals need no individual
-- normalization proofs.
record Test : Type where
  constructor test
  field
    read : Reading
    bit : Label → Bool
    acts : (i : Label) → fst read (word i) ≡ bit i
open Test public

private
  symbol : Label → Y →∙ K 60
  symbol a₉ = Sq⁺∙ 51 9 ∘∙ q₃
  symbol a₈₁ = Sq⁺∙ 52 8 ∘∙ (Sq⁺∙ 51 1 ∘∙ q₃)
  symbol a₇₂ = Sq⁺∙ 53 7 ∘∙ (Sq⁺∙ 51 2 ∘∙ q₃)
  symbol a₆₃ = Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 51 3 ∘∙ q₃)
  symbol a₆₂₁ = Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 52 2 ∘∙ (Sq⁺∙ 51 1 ∘∙ q₃))
  symbol b₇ = Sq⁺∙ 53 7 ∘∙ q₅
  symbol b₆₁ = Sq⁺∙ 54 6 ∘∙ (Sq⁺∙ 53 1 ∘∙ q₅)
  symbol b₅₂ = Sq⁺∙ 55 5 ∘∙ (Sq⁺∙ 53 2 ∘∙ q₅)
  symbol b₄₂₁ = Sq⁺∙ 56 4 ∘∙ (Sq⁺∙ 54 2 ∘∙ (Sq⁺∙ 53 1 ∘∙ q₅))
  symbol c₁ = Sq⁺∙ 59 1 ∘∙ q₆

  represents : (i : Label) → word i ≡ ∣ symbol i ∣₂
  represents a₉ = refl
  represents a₈₁ = refl
  represents a₇₂ = refl
  represents a₆₃ = refl
  represents a₆₂₁ = refl
  represents b₇ = refl
  represents b₆₁ = refl
  represents b₅₂ = refl
  represents b₄₂₁ = refl
  represents c₁ = refl

  abstract
    off : (f : K 51 →∙ Y) (r : AbGroupHom (H (K 51) 60) Scalars) (i : Label)
      → ((t : typ (K 51)) → fst (symbol i) (fst f t) ≡ fst (symbol i) (pt Y))
      → fst r (coHomFun∙ 60 f (word i)) ≡ false
    off f r i p = cong (fst r) (cong (coHomFun∙ 60 f) (represents i)
      ∙ cong ∣_∣₂ (constantPointed≡ (symbol i ∘∙ f) (funExt λ t → p t ∙ snd (symbol i))))
      ∙ pres1 (snd r)

module Direct (ext : Window.Basis.Extend 50 9) (w : Word → Bool) where
  module X = Selector 50 9 ext w
  module A = At (K 51)
  r : Reading
  r = compGroupHom (coHomHom∙ 60 from₃) X.χ
  private
    u = ∣ idfun∙ (K 51) ∣₂
    row : Label → Bool
    row a₉ = X.bit 10 (9 ∷ [])
    row a₈₁ = X.bit 10 (8 ∷ 1 ∷ [])
    row a₇₂ = X.bit 10 (7 ∷ 2 ∷ [])
    row a₆₃ = X.bit 10 (6 ∷ 3 ∷ [])
    row a₆₂₁ = X.bit 10 (6 ∷ 2 ∷ 1 ∷ [])
    row _ = false

    abstract
      value : (i : Label) → fst r (word i) ≡ row i
      value a₉ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (9 ∷ []) (SqRed⁺ 51 9 u)
          (A.R.word-agrees 51 (9 ∷ []) u) tt
      value a₈₁ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (8 ∷ 1 ∷ []) (SqRed⁺ 52 8 (SqRed⁺ 51 1 u))
          (A.R.word-agrees 51 (8 ∷ 1 ∷ []) u) tt
      value a₇₂ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (7 ∷ 2 ∷ []) (SqRed⁺ 53 7 (SqRed⁺ 51 2 u))
          (A.R.word-agrees 51 (7 ∷ 2 ∷ []) u) tt
      value a₆₃ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (6 ∷ 3 ∷ []) (SqRed⁺ 54 6 (SqRed⁺ 51 3 u))
          (A.R.word-agrees 51 (6 ∷ 3 ∷ []) u) tt
      value a₆₂₁ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (6 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 u)))
          (A.R.word-agrees 51 (6 ∷ 2 ∷ 1 ∷ []) u) tt
      value b₇ = off from₃ X.χ b₇ (λ _ → refl)
      value b₆₁ = off from₃ X.χ b₆₁ (λ _ → refl)
      value b₅₂ = off from₃ X.χ b₅₂ (λ _ → refl)
      value b₄₂₁ = off from₃ X.χ b₄₂₁ (λ _ → refl)
      value c₁ = off from₃ X.χ c₁ (λ _ → refl)

  result = test r row value

module Second (ext : Window.Basis.Extend 50 9) (w : Word → Bool) where
  module X = Selector 50 9 ext w
  module A = At (K 51)
  r : Reading
  r = compGroupHom (coHomHom∙ 60 fromᵥ) X.χ
  private
    u = ∣ idfun∙ (K 51) ∣₂
    row : Label → Bool
    row b₇ = X.bit 10 (7 ∷ 2 ∷ [])
    row b₆₁ = X.bit 10 (6 ∷ 1 ∷ 2 ∷ [])
    row b₅₂ = X.bit 10 (5 ∷ 2 ∷ 2 ∷ [])
    row b₄₂₁ = X.bit 10 (4 ∷ 2 ∷ 1 ∷ 2 ∷ [])
    row _ = false

    abstract
      value : (i : Label) → fst r (word i) ≡ row i
      value a₉ = off fromᵥ X.χ a₉ (λ _ → refl)
      value a₈₁ = off fromᵥ X.χ a₈₁ (λ _ → refl)
      value a₇₂ = off fromᵥ X.χ a₇₂ (λ _ → refl)
      value a₆₃ = off fromᵥ X.χ a₆₃ (λ _ → refl)
      value a₆₂₁ = off fromᵥ X.χ a₆₂₁ (λ _ → refl)
      value b₇ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (7 ∷ 2 ∷ []) (SqRed⁺ 53 7 (SqRed⁺ 51 2 u))
          (A.R.word-agrees 51 (7 ∷ 2 ∷ []) u) tt
      value b₆₁ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (6 ∷ 1 ∷ 2 ∷ []) (SqRed⁺ 54 6 (SqRed⁺ 53 1 (SqRed⁺ 51 2 u)))
          (A.R.word-agrees 51 (6 ∷ 1 ∷ 2 ∷ []) u) tt
      value b₅₂ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (5 ∷ 2 ∷ 2 ∷ []) (SqRed⁺ 55 5 (SqRed⁺ 53 2 (SqRed⁺ 51 2 u)))
          (A.R.word-agrees 51 (5 ∷ 2 ∷ 2 ∷ []) u) tt
      value b₄₂₁ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (4 ∷ 2 ∷ 1 ∷ 2 ∷ []) (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 51 2 u))))
          (A.R.word-agrees 51 (4 ∷ 2 ∷ 1 ∷ 2 ∷ []) u) tt
      value c₁ = off fromᵥ X.χ c₁ (λ _ → refl)

  result = test r row value

module Integral (ext : Window.Basis.Extend 45 14) (w : Word → Bool) where
  module X = Selector 45 14 ext w
  module A = At (K 46)
  r : Reading
  r = compGroupHom (coHomHom∙ 60 fromχ) X.χ
  private
    u = ∣ idfun∙ (K 46) ∣₂
    row : Label → Bool
    row a₉ = X.bit 10 (9 ∷ 4 ∷ 1 ∷ [])
    row a₈₁ = X.bit 10 (8 ∷ 1 ∷ 4 ∷ 1 ∷ [])
    row a₇₂ = X.bit 10 (7 ∷ 2 ∷ 4 ∷ 1 ∷ [])
    row a₆₃ = X.bit 10 (6 ∷ 3 ∷ 4 ∷ 1 ∷ [])
    row a₆₂₁ = X.bit 10 (6 ∷ 2 ∷ 1 ∷ 4 ∷ 1 ∷ [])
    row b₇ = X.bit 10 (7 ∷ 4 ∷ 2 ∷ 1 ∷ [])
    row b₆₁ = X.bit 10 (6 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ [])
    row b₅₂ = X.bit 10 (5 ∷ 2 ∷ 4 ∷ 2 ∷ 1 ∷ [])
    row b₄₂₁ = X.bit 10 (4 ∷ 2 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ [])
    row c₁ = X.bit 10 (1 ∷ 12 ∷ 1 ∷ [])

    abstract
      value : (i : Label) → fst r (word i) ≡ row i
      value a₉ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (9 ∷ 4 ∷ 1 ∷ []) (SqRed⁺ 51 9 (SqRed⁺ 47 4 (SqRed⁺ 46 1 u)))
          (A.R.word-agrees 46 (9 ∷ 4 ∷ 1 ∷ []) u) tt
      value a₈₁ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (8 ∷ 1 ∷ 4 ∷ 1 ∷ []) (SqRed⁺ 52 8 (SqRed⁺ 51 1 (SqRed⁺ 47 4 (SqRed⁺ 46 1 u))))
          (A.R.word-agrees 46 (8 ∷ 1 ∷ 4 ∷ 1 ∷ []) u) tt
      value a₇₂ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (7 ∷ 2 ∷ 4 ∷ 1 ∷ []) (SqRed⁺ 53 7 (SqRed⁺ 51 2 (SqRed⁺ 47 4 (SqRed⁺ 46 1 u))))
          (A.R.word-agrees 46 (7 ∷ 2 ∷ 4 ∷ 1 ∷ []) u) tt
      value a₆₃ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (6 ∷ 3 ∷ 4 ∷ 1 ∷ []) (SqRed⁺ 54 6 (SqRed⁺ 51 3 (SqRed⁺ 47 4 (SqRed⁺ 46 1 u))))
          (A.R.word-agrees 46 (6 ∷ 3 ∷ 4 ∷ 1 ∷ []) u) tt
      value a₆₂₁ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (6 ∷ 2 ∷ 1 ∷ 4 ∷ 1 ∷ []) (SqRed⁺ 54 6 (SqRed⁺ 52 2 (SqRed⁺ 51 1 (SqRed⁺ 47 4 (SqRed⁺ 46 1 u)))))
          (A.R.word-agrees 46 (6 ∷ 2 ∷ 1 ∷ 4 ∷ 1 ∷ []) u) tt
      value b₇ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (7 ∷ 4 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 53 7 (SqRed⁺ 49 4 (SqRed⁺ 47 2 (SqRed⁺ 46 1 u))))
          (A.R.word-agrees 46 (7 ∷ 4 ∷ 2 ∷ 1 ∷ []) u) tt
      value b₆₁ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (6 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 54 6 (SqRed⁺ 53 1 (SqRed⁺ 49 4 (SqRed⁺ 47 2 (SqRed⁺ 46 1 u)))))
          (A.R.word-agrees 46 (6 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ []) u) tt
      value b₅₂ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (5 ∷ 2 ∷ 4 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 55 5 (SqRed⁺ 53 2 (SqRed⁺ 49 4 (SqRed⁺ 47 2 (SqRed⁺ 46 1 u)))))
          (A.R.word-agrees 46 (5 ∷ 2 ∷ 4 ∷ 2 ∷ 1 ∷ []) u) tt
      value b₄₂₁ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (4 ∷ 2 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ []) (SqRed⁺ 56 4 (SqRed⁺ 54 2 (SqRed⁺ 53 1 (SqRed⁺ 49 4 (SqRed⁺ 47 2 (SqRed⁺ 46 1 u))))))
          (A.R.word-agrees 46 (4 ∷ 2 ∷ 1 ∷ 4 ∷ 2 ∷ 1 ∷ []) u) tt
      value c₁ = cong (fst X.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 60) refl))
        ∙ X.reads 10 (1 ∷ 12 ∷ 1 ∷ []) (SqRed⁺ 59 1 (SqRed⁺ 47 12 (SqRed⁺ 46 1 u)))
          (A.R.word-agrees 46 (1 ∷ 12 ∷ 1 ∷ []) u) tt

  result = test r row value
