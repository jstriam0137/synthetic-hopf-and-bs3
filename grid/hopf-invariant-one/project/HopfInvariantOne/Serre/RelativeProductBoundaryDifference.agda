{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.RelativeProductBoundaryDifference where

-- The boundary into the next actual relative group of the projected
-- suspension adjoint of the genuine Whitehead interval product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.Susp.Properties using (fromSusp→toΩ; ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import HopfInvariantOne.Geometry.CofiberCounit using (adjoint-postcompose)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.FiberSquareNaturality as Fibers
import HopfInvariantOne.Serre.RelativeProductAdjointComparison as Adj
import HopfInvariantOne.Serre.RelativeCornerDifference as Delta
import HopfInvariantOne.Serre.WhiteheadRelativeProduct as Product
import HopfInvariantOne.Serre.WhiteheadRelativeCorner as Corner

inverse-adjoint-post : {ℓ : Level} {X Y Z : Pointed ℓ}
  (u : Susp∙ (typ X) →∙ Y) (v : Y →∙ Z)
  → fromSusp→toΩ {A = X} (v ∘∙ u) ≡ Ω→ v ∘∙ fromSusp→toΩ {A = X} u
inverse-adjoint-post {X = X} {Y = Y} {Z = Z} u v = cong (fromSusp→toΩ {A = X} {B = Z})
  (cong (v ∘∙_) (sym (Iso.sec (ΩSuspAdjointIso {A = X} {B = Y}) u))
    ∙ adjoint-postcompose (fromSusp→toΩ {A = X} u) v)
  ∙ Iso.ret (ΩSuspAdjointIso {A = X} {B = Z}) _

module Construction {ℓ : Level} (A B C : Pointed ℓ) (μ : (A ⋀∙ B) →∙ C)
  (p₀ p₁ q₀ q₁ : ℕ) (p-range : p₀ ≤ p₁) (q-range : q₀ ≤ q₁)
  (k₀ k₁ : ℕ) (target-range : k₀ ≤ k₁)
  (ambient-bound : k₀ ≤ suc p₀ + suc q₀)
  (left-bound : k₁ ≤ suc p₁ + suc q₀)
  (right-bound : k₁ ≤ suc p₀ + suc q₁)
  (k₂ : ℕ) (next-range : k₁ ≤ k₂) (corner-bound : k₂ ≤ suc p₁ + suc q₁) where
  module R = Product.Construction A B C μ p₀ p₁ q₀ q₁ p-range q-range k₀ k₁
    target-range ambient-bound left-bound right-bound
  module W = Corner.Construction A B C μ p₀ p₁ q₀ q₁ p-range q-range k₀ k₁
    target-range ambient-bound left-bound right-bound k₂ next-range corner-bound
  module D = Delta.Construction A B C μ p₀ p₁ q₀ q₁ p-range q-range k₀ k₁
    target-range ambient-bound left-bound right-bound k₂ next-range corner-bound
  module I = R.I
  module J = R.J
  module U = Adj.Construction (I.LA.W.Cover (suc p₁)) (I.LB.W.Cover (suc q₁))
    (I.LA.lower (suc p₀) (suc p₁) (suc-≤-suc p-range) .fst)
    (I.LB.lower (suc q₀) (suc q₁) (suc-≤-suc q-range) .fst)
  drop₀ = I.LC.lower k₀ k₁ target-range
  projected-product : Susp∙ (typ D.Source) →∙ I.LC.W.Cover k₁
  projected-product = Fibers.projection drop₀ ∘∙ R.suspended-product
  projected-product-square : projected-product ≡ I.relative-pairing ∘∙ U.actual
  projected-product-square =
    sym (∘∙-assoc (Fibers.projection drop₀) I.Relative.on-fiber J.suspension-smash-to-relative)
    ∙ cong (_∘∙ J.suspension-smash-to-relative) I.Relative.projection-square
    ∙ ∘∙-assoc I.relative-pairing (Fibers.projection I.attachment) J.suspension-smash-to-relative
  actual-adjoint : D.Source →∙ Ω (I.LC.W.Cover k₁)
  actual-adjoint = fromSusp→toΩ projected-product

  abstract
    actual-adjoint-square : actual-adjoint ≡ Ω→ I.relative-pairing ∘∙ U.N.comparison
    actual-adjoint-square = cong (fromSusp→toΩ {A = D.Source}) projected-product-square
      ∙ inverse-adjoint-post {X = D.Source} U.actual I.relative-pairing
      ∙ cong (Ω→ I.relative-pairing ∘∙_) U.actual-adjoint-comparison

  actual-boundary : D.Source →∙ D.Target
  actual-boundary = Fibers.boundary W.drop ∘∙ actual-adjoint

  module At (n : ℕ) (x : πAb n D.Source .fst) where
    module Values = D.At n x

    actual-relative-difference : πAbMap n actual-boundary .fst x
      ≡ Values.G._+_ (Values.G.- Values.left-value) Values.right-value
    actual-relative-difference =
      cong (λ a → πAbMap n (Fibers.boundary W.drop ∘∙ a) .fst x) actual-adjoint-square
      ∙ Values.relative-difference
