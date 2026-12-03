{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinVacantColumns where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isContrΠ; isOfHLevelRespectEquiv)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToPath; isContr→Iso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Unit using (isContrUnit)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ∙)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using (isContr-Hⁿ⁺¹[Unit,G])
import HopfInvariantOne.Geometry.ColoredJoinRankBound as Bound
import HopfInvariantOne.Geometry.ColoredJoinNegativeDegrees as Negative
import HopfInvariantOne.Geometry.ColoredJoinLayerCohomology as Layer
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as P
open import HopfInvariantOne.Serre.HomologyEquivalence using (middle-contractible)

module At (B : Type₀) (b₀ : B) (m n : ℕ) (G : AbGroup ℓ-zero) where
  module R = Bound.At B b₀ m n G using (module F; module T)
  d = suc n
  above : ∀ j → d < j → isContr (R.F.H₁ j .fst)
  above j large = middle-contractible (R.F.S.L.complex j)
    (0ₕ∙ d , λ x → sym (Negative.At.zero-class B b₀ m j d G large x))
  private
    parameter : (u : P.Label m 0) → isContr (R.T.Parameters 0 u)
    parameter u = isOfHLevelRespectEquiv 0 (invEquiv (P.At.chart B b₀ u)) ((λ ()) , λ _ → funExt λ ())
    vertex : (u : P.Label m 0) → isContr (coHom d G (R.T.Parameters 0 u))
    vertex u = subst (λ X → isContr (coHom d G X)) (isoToPath (isContr→Iso isContrUnit (parameter u))) (isContr-Hⁿ⁺¹[Unit,G] n)
  first : isContr (R.F.H₁ 0 .fst)
  first = middle-contractible (R.F.S.L.complex 0)
    (isOfHLevelRespectEquiv 0 (invEquiv (Layer.At.coordinates B b₀ m 0 d G .fst)) (isContrΠ vertex))
