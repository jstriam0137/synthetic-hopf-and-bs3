{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NinthColumn where

-- The quotient of ΩS⁹ by its first two James stages starts with
-- one 24-cell. The cubic integral coordinate and the subsequent
-- cohomology gaps identify the spherical model up to degree 31.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import EightLetterRestriction using (U; module Domain)
import IntegralWordCoordinate
import StemSeven.JamesStage
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import ColumnRange
import CofibreGapMap
import RelativeMooreDetection

module M = StemSeven.JamesStage.At 6
private
  widen : {n : ℕ} {X : Type₀} (k : ℕ) → Dim.Dimension ℓ-zero n X → Dim.Dimension ℓ-zero (k + n) X
  widen zero d = d
  widen (suc k) d = Dim.weaken (widen k d)

  abstract
    dimension : Dim.Dimension ℓ-zero 22 (typ M.stage)
    dimension = widen 6 (Dim.pushout 15 (λ _ → tt) (fold⋁ ∘ M.J₂.W)
      (Dim.along-equiv (isoToEquiv (invIso (IsoSphereJoin 7 7))) (Dim.sphere 15))
      (widen 16 Dim.unit) (widen 8 (Dim.sphere 8)))

    stage : isConnected 9 (typ M.stage)
    stage = connectedFunPresConnected 9 {f = fst M.read}
      (isConnectedPath 9 (sphereConnected 9) _ _) (isConnectedFunSubtr 9 15 _ M.read-connected)

    gap : (k m : ℕ) → m + (3 + k) ≡ 9 → ColumnRange.Gap (24 + suc k) U
    gap k m e A f = T.map (pt (EM∙ A (24 + suc k)) ,_)
      (Iso.fun S.PathIdTrunc₀Iso (isContr→isProp (Domain.On.away A 3 k m e)
        S.∣ f ∣₂ S.∣ (λ _ → pt (EM∙ A (24 + suc k))) ∣₂))

  module Basis = IntegralWordCoordinate.At.With 4 tt Domain.encode 2 using (basis; coordinate)
  module Model = ColumnRange.At 20 (fst M.read) dimension M.read-connected
    Basis.coordinate Basis.basis (gap 0 6 refl) (gap 1 5 refl) (gap 2 4 refl) (gap 3 3 refl)
    using (cover)

module Relative = CofibreGapMap.At 8 23 stage M.read M.read-connected
open Relative public using (Y; j; connected; agrees) renaming (gap to comparison)

abstract
  cover : T.∥ Σ[ g ∈ (S₊∙ 24 →∙ Y) ] isConnectedFun 29 (fst g) ∥₁
  cover = Model.cover

private
  module Extend (g : S₊∙ 24 →∙ Y) (c : isConnectedFun 29 (fst g)) where
    module A = CofibreGapMap.At 4 28 (isConnectedSubtr 5 20 (sphereConnected 24)) g c
      using (Y; improves)

    abstract
      enough : isConnectedFun 32 (fst g)
      enough = A.improves e₃
        where
        e₀ : isConnected 30 (typ A.Y)
        e₀ = isConnectedCofib 28 {f = fst g} c
        e₁ : isConnected 31 (typ A.Y)
        e₁ = RelativeMooreDetection.At.rise g 27 (widen 3 (Dim.sphere 24)) e₀
          (ColumnRange.Quotient.lift-gap 27 (fst M.read) (widen 5 dimension) (gap 4 2 refl))
        e₂ : isConnected 32 (typ A.Y)
        e₂ = RelativeMooreDetection.At.rise g 28 (widen 4 (Dim.sphere 24)) e₁
          (ColumnRange.Quotient.lift-gap 28 (fst M.read) (widen 6 dimension) (gap 5 1 refl))
        e₃ : isConnected 33 (typ A.Y)
        e₃ = RelativeMooreDetection.At.rise g 29 (widen 5 (Dim.sphere 24)) e₂
          (ColumnRange.Quotient.lift-gap 29 (fst M.read) (widen 7 dimension) (gap 6 0 refl))

abstract
  through : T.∥ Σ[ g ∈ (S₊∙ 24 →∙ Y) ] isConnectedFun 32 (fst g) ∥₁
  through = T.map (λ { (g , c) → g , Extend.enough g c }) cover
