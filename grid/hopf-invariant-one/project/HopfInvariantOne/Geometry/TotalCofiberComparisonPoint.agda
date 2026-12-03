{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.TotalCofiberComparisonPoint where

-- The based path of the comparison is the retraction path at the apex.
-- The other two paths arise from composing strictly based maps.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl)
import HopfInvariantOne.Geometry.TotalCofiberBoundary as Boundary
import HopfInvariantOne.Geometry.CofiberEquivalence as Change

module Construction {ℓ : Level} {A B C D : Type ℓ}
  (f : A → B) (g : A → C) (u : B → D) (v : C → D)
  (square : (a : A) → u (f a) ≡ v (g a)) where
  module Bdy = Boundary.Construction f g u v square
  open Bdy using (comparison; cone-base)
  private
    module At (commutes : (x : cofib g) →
      Bdy.CommonSource.between (Bdy.L.left-map .fst x) ≡ Bdy.T.relative x) where
      module E = Change.Construction Bdy.T.relative Bdy.CommonSource.between
        (Bdy.L.left-equivalence .fst) (idEquiv (cofib u)) (λ x → sym (commutes x))
      cofiber-equiv = E.cofiberEquiv
      compare = compEquiv∙ Bdy.CommonSource.equivalence (invEquiv∙ cofiber-equiv)
      apex = retEq (cofiber-equiv .fst) (inl tt)
      at-point : compare .snd ≡ apex
      at-point = cong₂ _∙_
        (cong (cong (invEq (cofiber-equiv .fst))) (sym (rUnit refl)))
        (sym (lUnit apex)) ∙ sym (lUnit apex)

  comparison-point : comparison .snd ≡ cone-base
  comparison-point = At.at-point _
