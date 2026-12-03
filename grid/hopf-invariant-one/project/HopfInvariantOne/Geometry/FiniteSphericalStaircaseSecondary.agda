{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteSphericalStaircaseSecondary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedComp)
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Realization)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (module StageConnectivity)
open import HopfInvariantOne.Geometry.FiniteEMShiftedNaturality using (stage-homogeneous)
open import HopfInvariantOne.Geometry.FiniteEMComparison using (TowerSixMap)
open import HopfInvariantOne.Geometry.TowerSecondaryWindow using (TowerSix)
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.VerticalStaircase as Down
import HopfInvariantOne.Geometry.SmashStaircase as Grid
import HopfInvariantOne.Geometry.StrictStaircaseLengthTwoCorner as Corner
import HopfInvariantOne.Geometry.SphericalStaircaseSecondaryLift as Lift
import HopfInvariantOne.Geometry.LongIntervalComparisonSquares as Maps
import HopfInvariantOne.Geometry.FinitePageCharacteristicTwo as Two
import HopfInvariantOne.Geometry.LongIntervalSecondary as Long
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb)

module At (X Y : ℕ → Pointed₀) (f : (i : ℕ) → X (suc i) →∙ X i)
  (g : (j : ℕ) → Y (suc j) →∙ Y j) (i j : ℕ) where
  private
    grid = Grid.smashGrid X Y f g
    module S = Stair.Construction grid using (Stair)
    module D = Down.Construction grid using (step)
    module V = Corner.At X Y f g i j using (module N; middle; top; corner)
    X₂ = X (suc (suc i))
    Y₂ = Y (suc (suc j))
    ff = f i ∘∙ f (suc i)
    gg = g j ∘∙ g (suc j)
    C : ℕ → Pointed₀
    C n = S.Stair n i j
    d : (n : ℕ) → C (suc n) →∙ C n
    d n = D.step n i j
  -- The prior arrow may be any comparison out of the initial staircase.
  source : (Z : Pointed₀) → (C 0 →∙ Z) → TowerSix ℓ-zero
  source Z p = record { X₀ = Z ; X₁ = C 0 ; X₂ = C 1 ; X₃ = C 2 ; X₄ = C 3 ; X₅ = C 4 ;
    i₀ = p ; i₁ = d 0 ; i₂ = d 1 ; i₃ = d 2 ; i₄ = d 3 }
  module To {T₀ : Pointed₀} {L₀ L₁ L₂ L₃ L₄ : EMCoordinates} (tower : Realization T₀ L₀ L₁ L₂ L₃ L₄)
    (b₃ : (k : Fin (EMCoordinates.count L₃)) → 3 ≤ EMCoordinates.degree L₃ k)
    (b₄ : (k : Fin (EMCoordinates.count L₄)) → 3 ≤ EMCoordinates.degree L₄ k) where
    private
      module R = Realization tower using (tower; X₃; module S₃; module S₄; observations₃; observations₄)
      high = R.S₃.projection ∘∙ R.S₄.projection
      connected : isConnected 3 (typ (fiber∙ high))
      connected = isConnectedComp (R.S₃.projection .fst) (R.S₄.projection .fst) 3
        (StageConnectivity.projection-connected {X = R.X₃} {L = L₃} R.observations₃ 3 b₃)
        (StageConnectivity.projection-connected {X = R.S₃.next} {L = L₄} R.observations₄ 3 b₄) (pt R.X₃)
    module Along {Z : Pointed₀} {p : C 0 →∙ Z} (φ : TowerSixMap (source Z p) R.tower) where
      private
        module M = TowerSixMap φ
        module N = Maps.At {C = source Z p} {U = R.tower} φ using (upper)
        m = M.on₃ ∘∙ V.middle
        h = M.on₅ ∘∙ V.top
        square : m ∘∙ V.N.k ≡ high ∘∙ h
        square = ∘∙-assoc M.on₃ V.middle V.N.k ∙ cong (M.on₃ ∘∙_) V.corner
          ∙ sym (∘∙-assoc M.on₃ (d 2 ∘∙ d 3) V.top) ∙ cong (_∘∙ V.top) (sym N.upper)
          ∙ ∘∙-assoc high M.on₅ V.top
        module E = Lift.At.Corner X₂ Y₂ (ff .fst) (gg .fst) R.tower m h square connected
          (stage-homogeneous {X = R.X₃} {L = L₃} R.observations₃)
      module On (a b : ℕ) (x : πAb a V.N.J.FiberF .fst) (y : πAb b V.N.J.FiberG .fst) where
        module P = E.On a b x y using (n; representative; left; right; left-mixed; right-mixed; Readout; computes; antecedent; zero-on-later-image; module Modulo)
        private module W = Long.At R.tower P.n using (module P)
        mod-two : P.Readout ≡ W.P.TH.class P.left W.P.TH.Hg.+ W.P.TH.class P.right
        mod-two = cong (λ t → t W.P.TH.Hg.+ W.P.TH.class P.right) (Two.Target.inverse tower P.n P.left)
