{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.LayerDifferentialTailNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Geometry.CohomologyLayerComplex as Complex

module At {ℓ : Level} {A B C A′ B′ C′ : Pointed ℓ} (f : A →∙ B) (g : B →∙ C) (f′ : A′ →∙ B′) (g′ : B′ →∙ C′)
  (R : AbGroup ℓ) (d : ℕ) where
  module B₀ = Complex.Differential f g R d
  module T = Complex.Differential f′ g′ R d
  private module H = Exact.Functor R (suc d)
  module Across (m : T.Q.Cofiber →∙ B₀.Q.Cofiber) (m′ : T.F.Cofiber →∙ B₀.F.Cofiber)
    (square : (z : typ T.Q.Cofiber) → B₀.Geometric.layer-differential .fst (m .fst z) ≡
      suspFun∙ (m′ .fst) .fst (T.Geometric.layer-differential .fst z)) where
    private
      bdy = B₀.Geometric.layer-differential
      small = T.Geometric.layer-differential
    abstract
      differential : (z : coHomRed d R B₀.F.Cofiber) → coHomFun∙ (suc d) m (B₀.differential .fst z) ≡ T.differential .fst (coHomFun∙ d m′ z)
      differential z = cong (λ k → coHomFun∙ (suc d) m (k .fst z)) B₀.differential-is-layer-pullback
        ∙ H.compose m bdy (B₀.S.up .fst z)
        ∙ H.homotopy (bdy ∘∙ m) (suspFun∙ (m′ .fst) ∘∙ small) square (B₀.S.up .fst z)
        ∙ sym (H.compose small (suspFun∙ (m′ .fst)) (B₀.S.up .fst z))
        ∙ cong (coHomFun∙ (suc d) small) (B₀.S.up-natural m′ z)
        ∙ cong (λ k → k .fst (coHomFun∙ d m′ z)) (sym T.differential-is-layer-pullback)
