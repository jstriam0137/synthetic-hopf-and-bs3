{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductNativeWindow where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.FiniteEMTowerSix as Real
open import HopfInvariantOne.Geometry.FiniteEMTower using (Realization; EMCoordinates)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Target
import HopfInvariantOne.Geometry.FiniteAdamsSixWindow as Selected
import HopfInvariantOne.Geometry.FiniteSphericalStaircaseSecondary as Native
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Bottom
import HopfInvariantOne.Continuation.ProductVerticalConvolution as Vertical
import HopfInvariantOne.Continuation.ProductCornerReceiver as Receiver

private
  late : {Z : Pointed₀} {L₀ L₁ L₂ L₃ L₄ L₅ : EMCoordinates}
    (t : Real.SixLayerRealization Z L₀ L₁ L₂ L₃ L₄ L₅)
    → Realization (Real.SixLayerRealization.X₁ t) L₁ L₂ L₃ L₄ L₅
  late t = record { observations₀ = S.First.observations₁ ; observations₁ = S.First.observations₂ ;
    observations₂ = S.First.observations₃ ; observations₃ = S.First.observations₄ ; observations₄ = S.observations₅ }
    where module S = Real.SixLayerRealization t

  paste : ∀ {ℓ} {A B C A' B' C' : Pointed ℓ}
    {a : A' →∙ A} {b : B' →∙ B} {c : C' →∙ C}
    {f' : A' →∙ B'} {f : A →∙ B} {g' : B' →∙ C'} {g : B →∙ C}
    → c ∘∙ g' ≡ g ∘∙ b → b ∘∙ f' ≡ f ∘∙ a → c ∘∙ (g' ∘∙ f') ≡ (g ∘∙ f) ∘∙ a
  paste {a = a} {b} {c} {f'} {f} {g'} {g} p q =
    sym (∘∙-assoc c g' f') ∙ cong (_∘∙ f') p ∙ ∘∙-assoc g b f'
    ∙ cong (g ∘∙_) q ∙ sym (∘∙-assoc g f a)

  compose : ∀ {ℓ} {A B C : TowerSix ℓ} → TowerSixMap A B → TowerSixMap B C → TowerSixMap A C
  compose {A = a} {B = b} {C = c} f g = record { on₀ = G.on₀ ∘∙ F.on₀ ; on₁ = G.on₁ ∘∙ F.on₁ ; on₂ = G.on₂ ∘∙ F.on₂ ;
    on₃ = G.on₃ ∘∙ F.on₃ ; on₄ = G.on₄ ∘∙ F.on₄ ; on₅ = G.on₅ ∘∙ F.on₅ ;
    square₀ = paste {a = A.i₀} {B.i₀} {C.i₀} {F.on₁} {F.on₀} {G.on₁} {G.on₀} G.square₀ F.square₀ ;
    square₁ = paste {a = A.i₁} {B.i₁} {C.i₁} {F.on₂} {F.on₁} {G.on₂} {G.on₁} G.square₁ F.square₁ ;
    square₂ = paste {a = A.i₂} {B.i₂} {C.i₂} {F.on₃} {F.on₂} {G.on₃} {G.on₂} G.square₂ F.square₂ ;
    square₃ = paste {a = A.i₃} {B.i₃} {C.i₃} {F.on₄} {F.on₃} {G.on₄} {G.on₃} G.square₃ F.square₃ ;
    square₄ = paste {a = A.i₄} {B.i₄} {C.i₄} {F.on₅} {F.on₄} {G.on₅} {G.on₄} G.square₄ F.square₄ }
    where
    module F = TowerSixMap f
    module G = TowerSixMap g
    module A = TowerSix a
    module B = TowerSix b
    module C = TowerSix c

module At (b c u w : ℕ) (r : w ≤ b) (q : w ≤ c) (room : w ≤ u)
  (x : Bottom.Factor.Continuation b w r) (y : Bottom.Factor.Continuation c w q) where
  private
    module F = Bottom.Factor.On b w r x
    module G = Bottom.Factor.On c w q y
    module Actual = Receiver.At F.X G.X F.step G.step
    module Both = Actual.Both
    module M = Vertical.At b c u w r q room x y
    open M using (C; d)
  -- The second factor starts at its original stage one. Its smash grid
  -- is the shifted grid at every index, including its specified squares.
  module N = Native.At F.X (λ j → G.X (suc j)) F.step (λ j → G.step (suc j)) 1 0 using (source)
  open Both public using (corner; corner-square; prior; global-late)
  local = N.source (C 1) prior
  window : TowerSixMap local global-late
  window = Actual.window

  module Into {Z : Pointed₀} (tower : Target.Window.Tower u w room 6 Z) (φ : C 0 →∙ Z)
    (aug : M.L.E.W.AugmentationExact) (higher : M.L.E.W.HigherExact) where
    private
      module U = Selected.Window.Selected u w room tower
      module T = Real.SixLayerRealization U.actual
      module B = M.L.From M.base aug higher U.actual φ
    realization = late U.actual
    OrientedExtension = B.Whole
    extension : PT.∥ OrientedExtension ∥₁
    extension = M.On.choose tower φ aug higher

    induced : OrientedExtension → TowerSixMap local (Realization.tower realization)
    induced (h , _ , e) = compose window (B.On.Completed.late h e)
    native-comparison : PT.∥ TowerSixMap local (Realization.tower realization) ∥₁
    native-comparison = PT.map induced extension
