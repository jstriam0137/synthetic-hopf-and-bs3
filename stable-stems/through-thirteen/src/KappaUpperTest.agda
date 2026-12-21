{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module KappaUpperTest where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (CohomologySquares)
open import LayerWords using (H; module Layer)

open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.SteenrodLayerRealization using (pullback)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom; SqRed⁺-natural; module Connecting)
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
open import LayerWords using (module A)
open import OperationSpan using (K; u; tested; module Data; module Span)
open import KappaResolution
open IsGroupHom

open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Foundations.Isomorphism using (Iso)
import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
import KappaAxes
open import KappaPrimarySpan using (fund; primary)
import KappaPrimarySpan as Spans
import KappaTopColumns as Columns
open import KappaFirstLayer
open import HopfInvariantOne.Geometry.FiniteEMLifting using (finite-choice)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Data.Nat.Order using (_≤_; <→≢)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import FourCell

-- A second summand detects the only possible primary ambiguity.
-- On the Moore summand every degree-27 class restricts to zero.
-- Sq¹⁶ on the common bottom class is detected there by σ².
open import KappaSecondLayer using (Ladder)
import KappaSigmaMoore as SM
import KappaAugmented as Aug
import KappaPrimaryLine
import KappaSigmaTest
import SigmaRowLive

module Moore (m : SM.M →∙ S₊∙ 18) (eq : m ∘∙ SM.j ≡ SM.square) where
  module M = PointedArrow m
  private
    open Aug.Moore
    off = Sphere.Initial.other-degree 17
    gap = FourCell.At.gap
    abstract
      early : Early M.Cofiber
      early .Early.g₁₉ = gap m 18 m₁₈ (off 18 (λ e → <→≢ (0 , refl) (sym e)))
      early .Early.g₂₁ = gap m 20 m₂₀ (off 20 (λ e → <→≢ (2 , refl) (sym e)))
      early .Early.g₂₂ = gap m 21 m₂₁ (off 21 (λ e → <→≢ (3 , refl) (sym e)))
      early .Early.g₂₃ = gap m 22 m₂₂ (off 22 (λ e → <→≢ (4 , refl) (sym e)))
      early .Early.g₂₄ = gap m 23 m₂₃ (off 23 (λ e → <→≢ (5 , refl) (sym e)))
      early .Early.g₂₅ = gap m 24 m₂₄ (off 24 (λ e → <→≢ (6 , refl) (sym e)))
      early .Early.g₂₆ = gap m 25 m₂₅ (off 25 (λ e → <→≢ (7 , refl) (sym e)))
      g₂₇ : Gap M.Cofiber 27
      g₂₇ = gap m 26 m₂₆ (off 26 (λ e → <→≢ (8 , refl) (sym e)))
      g₂₈ : Gap M.Cofiber 28
      g₂₈ = gap m 27 m₂₇ (off 27 (λ e → <→≢ (9 , refl) (sym e)))
  abstract
    visible : (x : M.Cofiber →∙ K 18) → ¬ (coHomFun∙ 18 M.quotient ST.∣ x ∣₂ ≡ 0ₕ∙ 18) →
      ¬ ((v : H 34 (K 18)) → coHomFun∙ 34 x v ≡ 0ₕ∙ 34)
    visible x nz p = PT.rec isProp⊥ (λ l →
      KappaSigmaTest.At.visible x l early g₂₇ g₂₈ (lifted m)
        (SigmaRowLive.At.live m eq x nz l) p) (Initial.exists x early)

module At (η : S₊∙ 19 →∙ S₊∙ 18) {Y : Pointed₀} (req : Aug.Required Y) (v : Y →∙ S₊∙ 18)
  (m : SM.M →∙ S₊∙ 18) (eq : m ∘∙ SM.j ≡ SM.square) where
  module Q = Aug.For η v m
  module C = Q.Cells req
  module M = Moore m eq
  open Q using (X; right; base)
  abstract
    early : Early X
    early .Early.g₁₉ = C.gap₁₉
    early .Early.g₂₁ = C.gap₂₁
    early .Early.g₂₂ = C.gap₂₂
    early .Early.g₂₃ = C.gap₂₃
    early .Early.g₂₄ = C.gap₂₄
    early .Early.g₂₅ = C.gap₂₅
    early .Early.g₂₆ = C.gap₂₆

    ladder : (x : X →∙ K 18) (nz : ¬ (coHomFun∙ 18 base ST.∣ x ∣₂ ≡ 0ₕ∙ 18)) →
      ¬ (SqRed⁺ 18 2 ST.∣ x ∣₂ ≡ 0ₕ∙ 20) → Ladder x
    ladder x nz d .Ladder.early = early
    ladder x nz d .Ladder.g₂₈ = C.gap₂₈
    ladder x nz d .Ladder.g₃₀ = C.gap₃₀
    ladder x nz d .Ladder.detects = d
    ladder x nz d .Ladder.four = C.four
    ladder x nz d .Ladder.two = C.two
    ladder x nz d .Ladder.one = C.one
    ladder x nz d .Ladder.independent a t p = PT.rec (ST.squash₂ _ _) (λ l → sym p
      ∙ KappaPrimaryLine.At.separate x l right a (cong (coHomFun∙ 34 right) p ∙ Q.seven t)
        (M.visible (x ∘∙ right) (λ q → nz (sym (F.homotopy 18 (right ∘∙ M.M.quotient) base (λ _ → refl)
          ST.∣ x ∣₂) ∙ sym (F.compose 18 M.M.quotient right ST.∣ x ∣₂) ∙ q)))) (Initial.exists x early)
