{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeLowerStart where

-- The first-four lift can be chosen over the fixed front k and
-- the fixed integral tag, without disturbing the four readings.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T

private module ProbePinInitial where
  -- Pin an arbitrary lower lift by changing only the integral entry
  -- and its degree-63 track. Neither choice can affect degree ≤ 60.

  open import Cubical.Foundations.HLevels
  open import Cubical.Data.Bool using (false)
  open import Cubical.Data.Sigma using (Σ-syntax)
  open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import SuspendedProjectiveClass using (K)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)

  private module ProbePinVariation where
    -- Track 5 and the integral coordinate may be replaced as a pair.
    -- Their space of joint choices is connected through all levels used
    -- by the lower tests.
    open import Cubical.Data.Fin.Base using (Fin)
    import Cubical.HITs.Truncation as Tr
    open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
    open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
    open import StableProfiles using (P3)
    open import TwentyRelativeDomain using (P; coordinates; module I; module On)
    import ProbeUpperAlignment
    import MarkedLowStage

    module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
      module C = On false X o using (module F; next)
      module S = ProbeUpperAlignment.On C.F.q using (part; slice)
      open MarkedLowStage.Over X o using (cut)
      Y = C.next
      base : typ Y → typ X
      base y = fst (fst y)
      Tag : typ X → Type
      Tag x = Σ[ z ∈ typ I.Z ] S.slice (5 , tt) (x , z)
      forget : (y : typ Y) → Tag (base y)
      forget y = snd (fst y) , S.part y (5 , tt)
      put : (y : typ Y) → Tag (base y) → typ Y
      fst (put y t) = base y , fst t
      snd (put y t) j (0 , tt) = snd y j (0 , tt)
      snd (put y t) j (1 , tt) = snd y j (1 , tt)
      snd (put y t) j (2 , tt) = snd y j (2 , tt)
      snd (put y t) j (3 , tt) = snd y j (3 , tt)
      snd (put y t) j (4 , tt) = snd y j (4 , tt)
      snd (put y t) j (5 , tt) = snd t j
      snd (put y t) j (6 , tt) = snd y j (6 , tt)
      snd (put y t) j (7 , tt) = snd y j (7 , tt)
      snd (put y t) j (8 , tt) = snd y j (8 , tt)
      snd (put y t) j (9 , tt) = snd y j (9 , tt)
      abstract
        stable : (y : typ Y) (t : Tag (base y)) → fst cut (put y t) ≡ fst cut y
        stable y t = refl

        connected : (x : typ X) → isConnected 62 (Tag x)
        connected x = connected-sigma 62 (isConnectedSubtr 62 2 (isConnectedKn 62))
          (λ _ → isConnectedPath 62 (isConnectedSubtr 63 1 (isConnectedEM 63)) _ _)

        unit : (y : typ Y) → put y (forget y) ≡ y
        unit y i = fst y , λ j n → path n i j
          where
          path : (n : Fin 10) → S.part (put y (forget y)) n ≡ S.part y n
          path (0 , tt) = refl
          path (1 , tt) = refl
          path (2 , tt) = refl
          path (3 , tt) = refl
          path (4 , tt) = refl
          path (5 , tt) = refl
          path (6 , tt) = refl
          path (7 , tt) = refl
          path (8 , tt) = refl
          path (9 , tt) = refl

        same : {V : Type} → isOfHLevel 62 V → (f : typ Y → V) →
          (y : typ Y) (t : Tag (base y)) → f (put y t) ≡ f y
        same h f y t = cong (Tr.rec h (λ z → f (put y z)))
          (isContr→isProp (connected (base y)) Tr.∣ t ∣ Tr.∣ forget y ∣) ∙ cong f (unit y)

  open import Cubical.Foundations.Isomorphism using (Iso)
  import Cubical.HITs.SetTruncation as ST
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import StableTower using (T₁₂)
  import StableTimeline
  open import ChosenProbe using (c; reads)

  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
  open import TowerProbeEquations using () renaming (module C to G₀)
  import RelativeThirdCoordinate
  import ProbeFifthBase
  import ProbeLowerMeasurements
  import ProbeLowerComponent
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
  open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
  import ProbeLowerRaw

  import ProbeMeasuredLine
  import ProbePlusPinned
  open import TwentyRelativeDomain using (module I)
  open import ProbeContext using (U⁺)

  module Over (tower : T₁₂) where
    open ProbeContext.Over tower using (X₃; o₃; Realization; Y)

    open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
    open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
    open ProbeLowerComponent.Over tower using (base)
    open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

    open ProbeLowerRaw.Over tower using (Raw; Cut; point; place)
    private
      module A = ProbePinVariation.Over X₃ o₃ using (base; Tag; put; stable; same)
      module V = ProbePlusPinned.On c reads using (s; reads)
      Top = ProbeMeasuredLine.Over.top c reads

    module At-map (v : Realization) (g : U⁺ →∙ Y) (l : Low g v) (p : Cut g) where
      private
        y = C.third ∘∙ ((C.p ∘∙ C.projection) ∘∙ g)
        abstract
          same : ∣ y ∣₂ ≡ ∣ I.s ∘∙ V.s ∣₂
          same = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 63) refl)
            ∙ cong (λ z → SqRed⁺ 61 2 (SqRed⁺ 60 1 z)) (fst l) ∙ Top ∙ sym V.reads

      module With (b : y ≡ I.s ∘∙ V.s) where
        part : (u : typ U⁺) → A.Tag (A.base (fst g u))
        part u = fst V.s u , cong (λ a → _+ₖ_ {G = ℤ/2} {n = 63} a (fst (I.s ∘∙ V.s) u))
          (cong (λ h → fst h u) b) ∙ +ₖ≡id-ℤ/2 63 (fst (I.s ∘∙ V.s) u)
        h : typ U⁺ → typ Y
        h u = A.put (fst g u) (part u)
        module At-point (e : h (pt U⁺) ≡ pt Y) where
          f : U⁺ →∙ Y
          f = h , e
          abstract
            below : (n : ℕ) (z : Y →∙ K n) (d : isOfHLevel 62 (typ (K n))) →
              ∣ z ∘∙ f ∣₂ ≡ ∣ z ∘∙ g ∣₂
            below n z d = cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} n)
              (funExt λ u → A.same d (fst z) (fst g u) (part u)))

            low : Low f v
            low = (below 60 m (hLevelEM ℤ/2 60) ∙ fst l) ,
              (below 46 (fst (v (0 , tt))) (isOfHLevelPlus 14 (hLevelEM ℤ/2 46)) ∙ fst (snd (l))) ,
              (below 53 (fst (v (1 , tt))) (isOfHLevelPlus 7 (hLevelEM ℤ/2 53)) ∙ fst (snd (snd (l)))) ,
              (below 55 (fst (v (2 , tt))) (isOfHLevelPlus 5 (hLevelEM ℤ/2 55)) ∙ fst (snd (snd (snd (l))))) ,
              (below 60 (fst (v (3 , tt))) (isOfHLevelPlus 0 (hLevelEM ℤ/2 60)) ∙ snd (snd (snd (snd (l)))))

            ready₀ : Σ[ a ∈ Input ] Raw v a
            ready₀ = place v f low refl (λ u → A.stable (fst g u) (part u) ∙ p u)

      abstract
        obtain : T.∥ Σ[ a ∈ Input ] Raw v a ∥₁
        obtain = T.rec T.squash₁ (λ b → T.map (With.At-point.ready₀ b) (point (With.h b)))
          (Iso.fun ST.PathIdTrunc₀Iso same)

private module ProbeReferenceInput where
  -- The section over the measuring space reads the chosen degree-60 class.
  open import Cubical.Data.Nat using (_+_)
  open import Cubical.HITs.SetTruncation using (∣_∣₂)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
  open import StableTower using (T₁₂)
  open import TwentyRelativeStage using (module M)
  open import TowerProbe using (G)
  open import TowerProbeEquations using (module I; module From) renaming (module C to G₀)
  open import ThreeCellNormalized using (D; x)
  import StableTimeline
  import ProbeWideLow
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
  import ProbeFirstFourPull
  import ProbePartialReference
  import ProbeIntegralEquation
  import ProbePlus

  module Over (t : T₁₂) (c : G →∙ I.Z) (e : ∣ I.s ∘∙ c ∣₂ ≡ G₀.h) where
    open StableTimeline.Over t using (o₃; X₃)
    open ProbeWideLow.Over t c e using (module C; Realization; ready; presented)
    open ProbePlus.On c e using (U⁺; project)
    open ProbeFirstFourPull.Over t c e using (module G₁; module Given; j; m)
    private
      abstract
        bottom : (g : U⁺ →∙ C.next) → C.p ∘∙ (C.projection ∘∙ g) ≡ j →
          ∣ m ∘∙ g ∣₂ ≡ coHomFun∙ 60 project G₀.augmented
        bottom g p = cong ∣_∣₂ (∘∙-assoc C.m (C.p ∘∙ C.projection) g
          ∙ cong (C.m ∘∙_) (∘∙-assoc C.p C.projection g ∙ p)
          ∙ sym (∘∙-assoc C.m G₁.j project))
          ∙ cong (coHomFun∙ 60 project) (G₁.Given.read₅ ProbeIntegralEquation.first)
    module For (r : Realization) where
      module A = ProbePartialReference.On.Over c e X₃ o₃ ready presented r using (Input; Result; obtain)
      open A public using (Input; Result)
      input : Given.Proof r → Input
      input (g , p , q , low) = g , bottom g p , low
      abstract
        promote : T.∥ Given.Proof r ∥₁ → T.∥ Result ∥₁
        promote p = A.obtain (T.map input p)

      module At (h : D →∙ C.next) (base : ∣ m ∘∙ h ∣₂ ≡ ∣ x ∣₂)
        (normal : (i : M.Idx) → ∣ fst (r i) ∘∙ h ∣₂ ≡ 0ₕ∙ (1 + M.m i)) where
        abstract
          obtain : T.∥ Result ∥₁
          obtain = promote (Given.At.obtain r h base normal)

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import StableTower using (T₁₂)
import StableTimeline
open import ChosenProbe using (c; reads)

open import TowerProbeEquations using () renaming (module C to G₀)
import RelativeThirdCoordinate
import ProbeFifthBase
import ProbeLowerMeasurements
import ProbeLowerComponent
import ProbeFirstFourPull

import ProbeFrontInput
import ProbeLowerRaw

import ProbeContext

module Over (tower : T₁₂) where
  open ProbeContext.Over tower using (X₃; o₃; Realization)

  open RelativeThirdCoordinate.Over false X₃ o₃ using (m; module C)
  open ProbeFifthBase.Over tower using (first; last; aligned; Low; Pin)
  open ProbeLowerComponent.Over tower using (base)
  open ProbeLowerMeasurements.Over tower using (k; Input; Middle)

  open ProbeLowerRaw.Over tower using (Raw; Cut)
  private
    module A = ProbeFirstFourPull.Over tower c reads using (module K₁; module Given)
    module V = ProbeReferenceInput.Over tower c reads using (module For)
    module B = ProbePinInitial.Over.At-map tower using (obtain)

    abstract
      place : (v : Realization) (g : A.Given.Proof v) → Cut (fst g)
      place v (g , b , h , f) u = cong (λ j → fst j u) h
        ∙ cong (λ t → fst A.K₁.J.letter (fst t u)) (sym ProbeFrontInput.agrees)

      pin : (v : Realization) → A.Given.Proof v → T.∥ Σ[ a ∈ Input ] Raw v a ∥₁
      pin v f = B.obtain v (fst f) (snd (V.For.input v f)) (place v f)

  abstract
    obtain : (v : Realization) → T.∥ A.Given.Proof v ∥₁ → T.∥ Σ[ a ∈ Input ] Raw v a ∥₁
    obtain v r = T.rec T.squash₁ (pin v) r
