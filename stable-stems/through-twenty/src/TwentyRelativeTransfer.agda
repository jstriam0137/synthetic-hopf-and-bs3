{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyRelativeTransfer where

-- A common realization can be used to compare opposite orientations.
-- Retune the slot-6 track if needed, keeping the Sq⁴ reading fixed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST

private module TwentyRelativeAlignment where
  -- Of the three observations on D, only the degree-61 observation
  -- can distinguish two lifts with fourth-stage difference over κν².
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Data.Nat using (_+_)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
  open import Cubical.Algebra.AbGroup.Base
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
  open import AdamsStage using (Spots; module State)
  open import AdamsTerms using (H)
  open import StableProfiles using (P4)
  open import ThreeCellNormalized using (D)
  open import TwentyRelativeDomain using (Q)
  open import TwentyRelativeStage using (module M)
  open import TwentyRelativeLetter using (i₄)
  open import ThreeCellNormalized using (η₆₀; r; bottom)
  import MooreEtaNuSupport
  import ThreeCellDifference as Diff
  open ST using (∣_∣₂)

  module Over (X : Pointed₀) (o : Spots P4 41 X)
    (Y : Pointed₀) (v : Spots Q 41 Y) (c : isConnected 43 (typ Y))
    (φ : X →∙ Y) (agrees : (i : M.Idx) → ∣ v i ∘∙ φ ∣₂ ≡ ∣ o (i₄ i) ∣₂) where
    private
      module A = State.S Q 41 Y v using (next; projection)
      module Support = MooreEtaNuSupport.On η₆₀ r using (detect-bottom)
      down = isConnectedSubtr 40 3 c
      p = A.projection

    module At (x : D →∙ A.next) (b δ : D →∙ Y)
      (diff : Diff.At.Difference Y down (p ∘∙ x) b δ)
      (y : D →∙ X) (path : ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂) where
      private
        module F = Diff.At.Effect Y down (p ∘∙ x) b δ diff using (pull)
        module On (i : M.Idx) where
          private
            n = 1 + M.m i
            a = v i
            module U = AbGroupStr (snd (H D n))
          abstract
            same : ∣ o (i₄ i) ∘∙ y ∣₂ ≡ ∣ a ∘∙ b ∣₂
            same = cong (coHomFun∙ n y) (sym (agrees i))
              ∙ cong ∣_∣₂ (∘∙-assoc a φ y) ∙ cong (ST.map (a ∘∙_)) path
              ∙ F.pull n ∣ a ∣₂ ∙ cong (U._+ ∣ a ∘∙ b ∣₂) trivial ∙ U.+IdL _
              where
              trivial : ∣ a ∘∙ (p ∘∙ x) ∣₂ ≡ 0ₕ∙ n
              trivial = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n)
                (funExt λ z → λ j → snd (fst x z) j i))

      abstract
        three : ∣ o (3 , tt) ∘∙ (y ∘∙ bottom) ∣₂ ≡ 0ₕ∙ 60 →
          ∣ v (3 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 60
        three e = sym (On.same (3 , tt))
          ∙ Support.detect-bottom ∣ o (3 , tt) ∘∙ y ∣₂ (cong ∣_∣₂ (∘∙-assoc (o (3 , tt)) y bottom) ∙ e)

        five : ∣ o (5 , tt) ∘∙ y ∣₂ ≡ 0ₕ∙ 63 → ∣ v (5 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 63
        five e = sym (On.same (5 , tt)) ∙ e

private module TwentyRelativeRotation where
  -- Normalize the degree-61 observation without changing the map to
  -- the bottom space or the fixed track of Sq⁴.
  open import Cubical.Data.Bool using (Bool)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath; isConnected)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
  open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import StableProfiles using (P3; P2; R3)
  open import AdamsStage using (Spots; module State)
  open import ThreeCellNormalized using (D; x)
  open import ThreeCellLines using (module U)
  import ReflectedCoextension
  import ThreeCellAdjustment
  import TwentyRelativeStage
  import TwentyRelativeSwitch
  import TwentyFoldRead
  open ST using (∣_∣₂)

  module Over (l : Bool) (X : Pointed₀) (o : Spots P3 42 X)
    (ready : State.Ready P3 42 X o 32)
    (presented : State.From.Presented P3 42 X o P2 R3 32)
    (v : TwentyRelativeStage.At.Realization l X o ready presented) where
    open TwentyFoldRead.On l X o using (module C; read)
    private
      module A = TwentyRelativeSwitch.On l X o (fst ready) using (j; connected; module At; F)
      module V = TwentyRelativeStage.At.W l X o ready presented using (module R; module E)
      c = isConnectedSubtr 40 3 V.E.connected
      a = fst (v (3 , tt))
      b = fst (v (4 , tt))
      d = fst (v (5 , tt))
      module M = ThreeCellAdjustment.On A.j A.connected c ∣ a ∣₂ ∣ b ∣₂ ∣ d ∣₂ using (Switch; module At)
      module P = V.R 60 (23 , refl) using (module High; boundary)
      module Q = V.R 61 (22 , refl) using (module High; boundary)
      module R = V.R 63 (20 , refl) using (module High; boundary)
      module S = A.At ∣ a ∣₂ ∣ b ∣₂ ∣ d ∣₂
        (cong P.High.pull (sym (snd (v (3 , tt)))) ∙ P.boundary ∣ a ∣₂)
        (cong Q.High.pull (sym (snd (v (4 , tt)))) ∙ Q.boundary ∣ b ∣₂)
        (cong R.High.pull (sym (snd (v (5 , tt)))) ∙ R.boundary ∣ d ∣₂) D U.small ∣ x ∣₂
      abstract
        switch : T.∥ M.Switch ∥₁
        switch = S.exists

    module At (g : D →∙ C.next) where
      Result = Σ[ h ∈ (D →∙ C.next) ]
        (C.projection ∘∙ h ≡ C.projection ∘∙ g) × (∣ read ∘∙ h ∣₂ ≡ ∣ read ∘∙ g ∣₂) ×
        (∣ a ∘∙ h ∣₂ ≡ ∣ a ∘∙ g ∣₂) × (∣ b ∘∙ h ∣₂ ≡ 0ₕ∙ 61) × (∣ d ∘∙ h ∣₂ ≡ ∣ d ∘∙ g ∣₂)

      private
        complete : M.At.Result g → T.∥ Result ∥₁
        complete (h , p , f , j , k) = T.rec T.squash₁ step (Iso.fun ST.PathIdTrunc₀Iso p)
          where
          cF : isConnected 3 (typ A.F)
          cF = connected-sigma 3 (isConnectedSubtr 3 58 (isConnectedEM {G' = ℤ/2} 60))
            (λ a → isConnectedPath 3 (isConnectedSubtr 4 61 (isConnectedEM {G' = ℤ/2} 64))
              (fst (Sq⁺∙ 60 4) a) _)
          step : A.j ∘∙ h ≡ A.j ∘∙ g → T.∥ Result ∥₁
          step q = T.map (λ z → h , z , right , f , j , k) (Iso.fun ST.PathIdTrunc₀Iso left)
            where
            left = ReflectedCoextension.point (isConnectedSubtr 3 41 (C.connected (fst ready)))
              (C.projection ∘∙ h) (C.projection ∘∙ g) (λ i z → fst (fst (q i) z))
            right = ReflectedCoextension.point cF (read ∘∙ h) (read ∘∙ g)
              (λ i z → snd (fst (q i) z))

      abstract
        obtain : T.∥ Result ∥₁
        obtain = T.rec T.squash₁ complete (M.At.adjust g switch)

open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import StableTower using (T₁₂; x₃)
open import TwentyChosenGamma using (D; bottom; γ)
open import KappaNuSquare using (κν²)
open import TwentyRelativeStage using (module M)
import StableTimeline
import KappaNuSquare
import ThreeCellDifference
import TwentyRelativeStage
import TwentyRelativePull
import TwentyRelativeInclusion
import TwentyRelativeOperation
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.FiniteEMLifting using (module Coordinates)
open import ThreeCellLines using (module U)
import TwentyFoldRead

import TwentyGammaDetection
open ST using (∣_∣₂)

module Over (t : T₁₂) (l : Bool) where
  open StableTimeline.Over t using (t₃; t₄; t₅; X₃; X₄; o₃; o₄)
  open TwentyRelativeInclusion.On l X₃ o₃ using (module C; α; φ; formula)
  open TwentyGammaDetection.Over t using (low)
  open KappaNuSquare.Over t using (f₄)
  private
    ready = fst (snd (snd (x₃ t₃)))
    presented = snd (snd (snd (x₃ t₃)))
    module R = TwentyRelativeStage.At l X₃ o₃ ready presented using (Realization; module W)
  connected = R.W.E.connected

  module At (v : R.Realization) where
    module A = TwentyRelativeOperation.Over l X₃ o₃ ready presented v
      using (Observation; module S)
    private
      module P = TwentyRelativePull.Over.At l X₃ o₃ ready presented α φ formula (snd t₄) v using (reads)
      module E = TwentyRelativeAlignment.Over X₄ o₄
        C.next (λ i → fst (v i)) connected φ P.reads using (module At)
      module Adjust = TwentyRelativeRotation.Over.At l X₃ o₃ ready presented v using (Result; obtain)
      module Differ (a b : D →∙ C.next) =
        ThreeCellDifference.At C.next (isConnectedSubtr 40 3 connected) a b
      open TwentyFoldRead.On l X₃ o₃ using (read)
      r : (i : M.Idx) → C.next →∙ M.factors i
      r i = fst (v i)
      step = A.S.projection

    Result : (D →∙ C.next) → Type
    Result b = Σ[ x′ ∈ (D →∙ A.S.next) ]
      (C.projection ∘∙ (step ∘∙ x′) ≡ C.projection ∘∙ b) ×
      (∣ read ∘∙ (step ∘∙ x′) ∣₂ ≡ ∣ read ∘∙ b ∣₂)

    private
      module Given (b : D →∙ C.next)
        (three : ∣ r (3 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 60) (five : ∣ r (5 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 63) where
        module With (z : Adjust.Result b) where
          h = fst z
          module V = Coordinates {L = M.coordinates} r h using (CoordinateZero; merely-lift)
          private
            clear : V.CoordinateZero
            clear (0 , _) = U.small 44 (13 , refl) _
            clear (1 , _) = U.small 51 (6 , refl) _
            clear (2 , _) = U.small 53 (4 , refl) _
            clear (3 , _) = fst (snd (snd (snd z))) ∙ three
            clear (4 , _) = fst (snd (snd (snd (snd z))))
            clear (5 , _) = snd (snd (snd (snd (snd z)))) ∙ five
            clear (suc (suc (suc (suc (suc (suc _))))) , ())

          abstract
            obtain : T.∥ Result b ∥₁
            obtain = T.map (λ { (w , p) → w , cong (C.projection ∘∙_) p ∙ fst (snd z)
              , cong (λ j → ∣ read ∘∙ j ∣₂) p ∙ fst (snd (snd z)) }) (V.merely-lift clear)
        abstract
          obtain : T.∥ Result b ∥₁
          obtain = T.rec T.squash₁ With.obtain (Adjust.obtain b)

    abstract
      edges : (x : D →∙ A.S.next) (a b δ : D →∙ C.next) → ∣ step ∘∙ x ∣₂ ≡ ∣ a ∣₂ →
        Differ.Difference a b δ → (y : D →∙ X₄) → ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂ →
        fst low ∣ y ∘∙ bottom ∣₂ ≡ 1π' 60 →
        fst f₄ (fst (π'∘∙Hom 65 y) γ) ≡ κν² →
        (∣ r (3 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 60) × (∣ r (5 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 63)
      edges x a b δ p diff y path bottom-zero high =
        T.rec (isProp× (ST.squash₂ _ _) (ST.squash₂ _ _)) (λ i → use (subst (λ j → Differ.Difference j b δ) (sym i) diff))
          (Iso.fun ST.PathIdTrunc₀Iso p)
        where
        module F = TwentyGammaDetection.Over.At t y high
        use : Differ.Difference (step ∘∙ x) b δ →
          (∣ r (3 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 60) × (∣ r (5 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 63)
        use d = G.three (F.bottom-zero bottom-zero) , G.five F.top
          where module G = E.At x b δ d y path

      align : (x : D →∙ A.S.next) (a b δ : D →∙ C.next) → ∣ step ∘∙ x ∣₂ ≡ ∣ a ∣₂ →
        Differ.Difference a b δ → (y : D →∙ X₄) → ∣ φ ∘∙ y ∣₂ ≡ ∣ δ ∣₂ →
        fst low ∣ y ∘∙ bottom ∣₂ ≡ 1π' 60 →
        fst f₄ (fst (π'∘∙Hom 65 y) γ) ≡ κν² → T.∥ Result b ∥₁
      align x a b δ p diff y path bottom-zero high =
        Given.obtain b (fst z) (snd z)
        where
        z : (∣ r (3 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 60) × (∣ r (5 , tt) ∘∙ b ∣₂ ≡ 0ₕ∙ 63)
        z = edges x a b δ p diff y path bottom-zero high
