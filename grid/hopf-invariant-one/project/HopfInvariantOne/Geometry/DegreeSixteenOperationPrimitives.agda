{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.DegreeSixteenOperationPrimitives where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-refl; ≤-sucℕ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.DegreeSixteenPrimitivePage as Page
import HopfInvariantOne.Geometry.InitialSphereKernel as Sphere
import HopfInvariantOne.Geometry.FiniteEMConnectivity as EM
import HopfInvariantOne.Geometry.CofiberCohomologyExact as LES
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.SphereAugmentationPrimitive as P
import HopfInvariantOne.Geometry.AugmentedOperationDualComparison as T

private
  module S = Sphere.Construction 58 using (module I; P; E; singleton-iso)
  module I = S.I using (coordinate; observations; fundamental; module S)
  module Q = PointedArrow I.S.projection using (Cofiber; quotient)
  u : Q.Cofiber →∙ S.E
  u = I.coordinate ∘∙ I.S.layer-evaluation
  module F (d : ℕ) = LES.Functor ℤ/2 d
  over : (d : ℕ) (x : coHomRed d ℤ/2 S.E) → coHomFun∙ d Q.quotient (coHomFun∙ d u x) ≡ coHomFun∙ d I.fundamental x
  over d x = F.compose d Q.quotient u x ∙ F.homotopy d (u ∘∙ Q.quotient) I.fundamental (λ _ → refl) x
  inc : S.E →∙ S.P
  inc = Iso.inv S.singleton-iso , refl
  product-equiv : (d : ℕ) → isEquiv (coHomFun∙ {G = ℤ/2} d I.coordinate)
  product-equiv d = isoToIsEquiv (iso (coHomFun∙ d I.coordinate) (coHomFun∙ d inc)
    (λ x → F.compose d I.coordinate inc x ∙ F.homotopy d (inc ∘∙ I.coordinate) (idfun∙ _) (Iso.ret S.singleton-iso) x ∙ F.identity d _ x)
    (λ x → F.compose d inc I.coordinate x ∙ F.homotopy d (I.coordinate ∘∙ inc) (idfun∙ _) (Iso.sec S.singleton-iso) x ∙ F.identity d _ x))
  module Stable = EM.StageConnectivity.Range I.observations 59 59
    (EM.connected-type-≤ 60 61 ≤-sucℕ (sphereConnected 60)) (λ _ → ≤-refl) (λ _ → ≤-refl) (λ _ → 58 , refl)
    using (layer-cohomology-equivalence)
  chart : (d : ℕ) → d ≤ 76 → isEquiv (coHomFun∙ {G = ℤ/2} d u)
  chart d bound = subst isEquiv (funExt (F.compose d I.S.layer-evaluation I.coordinate))
    (compEquiv (coHomFun∙ d I.coordinate , product-equiv d) (Stable.layer-cohomology-equivalence ℤ/2 d (≤-trans bound (42 , refl)) .fst) .snd)
  module C = T.At Q.quotient I.fundamental u 74 over chart using (equivalence)
module Operations = P.On I.fundamental 74 using (Forms; composite; AugmentationIdeal)
Continuation = Page.Continuation
presentation : PT.∥ Continuation ∥₁
presentation = Page.presentation
module Actual (tail : Continuation) where
  module E = Page.Actual tail using (module E; equivalence)
  -- In internal degree 16, E₂ in filtration one is the dual of the
  -- indecomposables of the augmentation ideal of genuine operations.
  equivalence : AbGroupEquiv E.E.E₂ Operations.Forms
  equivalence = compGroupEquiv E.equivalence C.equivalence
