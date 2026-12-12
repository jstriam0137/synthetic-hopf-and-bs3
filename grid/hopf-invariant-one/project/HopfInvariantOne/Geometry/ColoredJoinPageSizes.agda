{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPageSizes where

-- The row product bounds cohomology in total degree d = suc n.
-- Its factors at the vertex and beyond d are both one, so only
-- the rows from 1 to d need an independent cardinality estimate.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEquiv; isEquiv)
open import Cubical.Foundations.HLevels using (isContrΠ; isOfHLevelRespectEquiv)
open import Cubical.Foundations.Isomorphism using (isoToPath; isContr→Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Data.Unit using (isContrUnit)
open import Cubical.Data.FinSet.Base using (FinSet; isFinSet; card)
open import Cubical.Data.FinSet.Cardinality using (isContr→card≡1)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ∙)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using (isContr-Hⁿ⁺¹[Unit,G])
open import HopfInvariantOne.Serre.HomologyEquivalence using (middle-contractible)
import HopfInvariantOne.Algebra.FiniteDiagonalCardinality as Numbers
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Join
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as Params
import HopfInvariantOne.Geometry.ColoredJoinLayerCohomology as Layer
import HopfInvariantOne.Geometry.ColoredJoinNegativeDegrees as Negative

private
  fold : (s : ℕ → ℕ) (b : ℕ → ℕ → ℕ) → (∀ j → b j 0 ≡ 1)
    → (∀ j l → b j (suc l) ≡ b (suc j) l · s j) → ∀ j l → b j l ≡ Numbers.product s j l
  fold s b z step j zero = z j
  fold s b z step j (suc l) = step j l ∙ cong (_· s j) (fold s b z step (suc j) l)

  module Columns (B : Type₀) (b₀ : B) (m n : ℕ) (G : AbGroup ℓ-zero) where
    d = suc n
    H : ℕ → Type₀
    H j = Join.At.F.H₁ B b₀ m n G j .fst

    -- Above d the layer has negative cohomological degree.
    above : ∀ j → d < j → isContr (H j)
    above j large = middle-contractible (Join.At.F.S.L.complex B b₀ m n G j)
      (0ₕ∙ d , λ x → sym (Negative.At.zero-class B b₀ m j d G large x))

    -- At the vertex the parameter space is contractible and d is positive.
    parameter : (u : Params.Label m 0) → isContr (Join.At.T.Parameters B b₀ m n G 0 u)
    parameter u = isOfHLevelRespectEquiv 0 (invEquiv (Params.At.chart B b₀ u)) ((λ ()) , λ _ → funExt λ ())

    point : (u : Params.Label m 0) → isContr (coHom d G (Join.At.T.Parameters B b₀ m n G 0 u))
    point u = subst (λ X → isContr (coHom d G X))
      (isoToPath (isContr→Iso isContrUnit (parameter u))) (isContr-Hⁿ⁺¹[Unit,G] n)

    first : isContr (H 0)
    first = middle-contractible (Join.At.F.S.L.complex B b₀ m n G 0)
      (isOfHLevelRespectEquiv 0 (invEquiv (Layer.At.coordinates B b₀ m 0 d G .fst)) (isContrΠ point))

    -- Prove both equations before specializing the finiteness witnesses.
    module Closed (f : ∀ j → isFinSet (H j)) where
      abstract
        vacant : ∀ j → d < j → f j .fst ≡ 1
        vacant j large = isContr→card≡1 (H j , f j) (above j large)

        vertex : f 0 .fst ≡ 1
        vertex = isContr→card≡1 (H 0 , f 0) first

module At (B : Type₀) (b₀ : B) (m n : ℕ) where
  d = suc n

  module From
    (parameters : ∀ s t → s + t ≤ suc d → (u : Params.Label m s) →
      isFinSet (coHom t ℤ/2 (Join.At.T.Parameters B b₀ m n ℤ/2 s u)))
    (detect : isEquiv (Join.At.ρ B b₀ m n ℤ/2 m .fst)) where
    row : ℕ → FinSet ℓ-zero
    row = Join.At.With.page-row B b₀ m n ℤ/2 parameters detect

    size : ℕ → ℕ
    size j = card (row j)

    bound : ℕ → ℕ → ℕ
    bound = Join.At.With.row-product B b₀ m n ℤ/2 parameters detect

    folds : ∀ j l → bound j l ≡ Numbers.product size j l
    folds = fold size bound (λ j → refl) (λ j l → refl)

    open Columns.Closed B b₀ m n ℤ/2 (λ j → row j .snd) public using (vacant; vertex)
