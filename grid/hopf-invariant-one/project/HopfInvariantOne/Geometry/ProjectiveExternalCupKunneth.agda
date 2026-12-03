{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ProjectiveExternalCupKunneth where

-- The specified exterior-cup Künneth isomorphism with one RP∞ factor,
-- in arbitrary degree and over an arbitrary (unpointed) left space.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomGr)
import HopfInvariantOne.Algebra.MilnorProjectiveScalars as RP
import HopfInvariantOne.Geometry.ProjectiveCupBasisRepresentatives as B
import HopfInvariantOne.Geometry.ProjectiveCupDegrees as Degrees
import HopfInvariantOne.Geometry.ProjectiveCupActualColumn as Col
import HopfInvariantOne.Geometry.ExternalCupDiagonalGroups as Diagonal
import HopfInvariantOne.Geometry.FiniteExternalCupComparison as E
import HopfInvariantOne.Geometry.FiniteExternalCupCriterion as W
import HopfInvariantOne.Geometry.FiniteExternalCupKunnethGroup as K
import HopfInvariantOne.Geometry.SingleExternalCupAxis as One
open import HopfInvariantOne.Geometry.FiniteExternalCupHomotopy using (action)

module At (d : ℕ) where
  module J = Degrees.At d
  module F = E.At RP.X ℤ/2Ring d (suc d) J.p J.q J.degree (λ i → B.rep (J.q i))
  module Test = W.At RP.X ℤ/2Ring d (suc d) J.p J.q J.degree (λ i → B.rep (J.q i))

  single : (k : ℕ) (le : k ≤ d) → isEquiv (action k F.Φ)
  single k le = Row.detects F.Φ (F.column j) (F.Comparison.on-axis j)
    (subst (λ h → isEquiv (action h (F.column j))) (J.located k le)
      (Col.actual (J.p j) (J.q j) (J.degree j) (F.column j) (λ _ _ → refl)))
    where
    j = J.at k le
    module Row = One.At F.X (λ i → isHomogeneousEM (J.p i)) k j
      (λ i other → Diagonal.At.off-diagonal ℤ/2 k (J.p i) (J.distinct k le i other))

  mapping : isEquiv (F.Φ .fst)
  mapping = Test.recognizes single

  module Over (A : Type₀) where
    module H = K.At RP.X ℤ/2Ring d (suc d) J.p J.q J.degree (λ i → B.rep (J.q i)) A
    kunneth : AbGroupEquiv H.Source H.Target
    kunneth = H.comparison mapping
    coefficient : (i : J.Labels) → AbGroupHom H.Target (coHomGr (J.p i) ℤ/2 A)
    coefficient i = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv kunneth)) ((λ x → x i) , makeIsGroupHom λ _ _ → refl)
    reads : (i : J.Labels) (xs : H.Source .fst) → coefficient i .fst (H.external .fst xs) ≡ xs i
    reads i xs = funExt⁻ (retEq (kunneth .fst) xs) i
