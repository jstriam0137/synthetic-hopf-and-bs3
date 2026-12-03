{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.CohomologyConnectingSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.HITs.Susp.Base using (suspFun∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Basic

module At {ℓ : Level} {A B A′ B′ : Pointed ℓ}
  (f : A →∙ B) (g : A′ →∙ B′) (a : A →∙ A′) (b : B →∙ B′)
  (commutes : (x : typ A) → b .fst (f .fst x) ≡ g .fst (a .fst x)) where
  map = Cof.cofiber-map∙ (f .fst) (g .fst) (a .fst) (b .fst) commutes

  module In (G : AbGroup ℓ) (d : ℕ) where
    private
      module F = LES.Sequence f G d
      module H = LES.Sequence g G d
      module P = Basic.Functor G (suc d)
    connecting-square : (y : coHomRed d G A′)
      → coHomFun∙ (suc d) map (H.connecting .fst y) ≡ F.connecting .fst (coHomFun∙ d a y)
    connecting-square y =
      P.compose map (Cof.connecting∙ (g .fst)) u
      ∙ cong (λ h → coHomFun∙ (suc d) h u)
          (Cof.connecting-natural∙ (f .fst) (g .fst) (a .fst) (b .fst) commutes)
      ∙ sym (P.compose (Cof.connecting∙ (f .fst)) (suspFun∙ (a .fst)) u)
      ∙ cong (F.T.connecting-pullback .fst) (F.S.up-natural a y)
      where u = H.S.up .fst y
