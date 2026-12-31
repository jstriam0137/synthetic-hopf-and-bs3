{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontObservation where

-- Read the rotated point and its nullhomotopy in one fibre.
-- The resulting measurement works with unpointed comparison paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SetTruncation using (∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import StableTower using (T₁₂; x₂)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
import StableTimeline
open import ProbeWideMark using (W; to-U; character)

open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import ProbeRotationColumns using (M)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
import TwentyRelativeColumn
import ProbeSeventhSphere
import MarkedLowStage
import ProbeRotationCalibration as Cal
import ProbeFrontPath
import ProbePairedLift
import ProbeFrontRotation
import ProbeTestColumn
import ProbeCommonBase
import ProbeNinthComparison
import EMTrackPrepend

open import ProbeContext using (U⁺; NullTrack)

module Over (tower : T₁₂) where
  open StableTimeline.Over tower using (t₂; X₂; module B₂)
  open ProbeContext.Over tower using (X₃; o₃; ready; Realization; Y)

  open ProbeFrontPath.Over tower using (β; tail; base)
  open MarkedLowStage.Over X₃ o₃ using (cut; low; module C)
  open ProbeFrontRotation.Over X₃ o₃ using (b)
  open ProbeCommonBase.Over tower using (Common)
  open ProbePairedLift.Over tower using (Third; module Column)
  open ProbeNinthComparison.Over tower using (Base; Hit)
  target : typ W → typ Base
  target w = fst β (fst tail w)
  Across : (U⁺ →∙ Y) → Type
  Across g = (w : typ W) → fst cut (fst g (fst to-U w)) ≡ target w

  private
    module E = TwentyRelativeColumn.E using (L; connected)
    abstract
      c₂ : isConnected 3 (typ X₂)
      c₂ = isConnectedSubtr 3 42 (fst (fst (snd (snd (x₂ t₂)))))
      cB : isConnected 3 (typ C.B)
      cB = isConnectedSubtr 3 41 (C.connected (fst ready))
      cC : isConnected 3 (typ Y)
      cC = connected-sigma 3 cB
        (λ x → isConnectedPath 3 (isConnectedSubtr 4 40 E.connected) (fst C.F.q x) (pt E.L))

  open ProbeSeventhSphere.Over tower public using (Reach)
  Test : Third → Type
  Test r = (g : S₊∙ 60 →∙ Y) →
    ∣ B₂.S.projection ∘∙ ((C.p ∘∙ C.projection) ∘∙ g) ∣₂ ≡ ∣ const∙ _ _ ∣₂ →
    ∣ fst r ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂

  module At-column (r : Third) (test : Test r) where
    open Column r using (z; columns)
    module Tail = ProbeFrontRotation.Over.At X₃ o₃ β c₂ B₂.S.projection base cC z
      test using (Choice; turn; formula; exists; enough; below)
    module V = ProbeTestColumn.On (z ∘∙ b) columns using (Total; level; read; same; Data; mark)
    open Tail public using (Choice; enough; exists)
    turn : (g : U⁺ →∙ Y) → Across g → typ W → typ M
    turn g p w = Tail.turn (fst g (fst to-U w)) (fst tail w) (p w)
    Ready : (g : U⁺ →∙ Y) → Across g → Type
    Ready g p = Σ[ e ∈ turn g p (pt W) ≡ pt M ] Cal.Tame (turn g p , e)
    module By (a : Choice) where
      view : (y : typ Y) (w : typ W) → fst cut y ≡ target w →
        fst z y ≡ pt (K 60) → V.Total
      view y w p n = Tail.turn y (fst tail w) p , sym (Tail.formula a y (fst tail w) p) ∙ n

      module At-map (g : U⁺ →∙ Y) (p : Across g) (e : Ready g p) where
        private
          u : W →∙ M
          u = turn g p , fst e
          abstract
            all : (x : fst (H Y 59)) → coHomFun∙ 59 (g ∘∙ to-U) x ≡
              coHomFun∙ 59 u (coHomFun∙ 59 b x)
            all = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
              λ f → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 59)
                (funExt λ w → Tail.below 59 f (hLevelEM ℤ/2 59) a
                  (fst g (fst to-U w)) (fst tail w) (p w)))
        silent : (x : fst (H Y 59)) → fst character (coHomFun∙ 59 (g ∘∙ to-U) x) ≡ false
        silent x = cong (fst character) (all x) ∙ snd (snd (snd e)) (coHomFun∙ 59 b x)
        mark : NullTrack (fst (z ∘∙ (g ∘∙ to-U)))
        mark = EMTrackPrepend.On.prepend 58 W character
          (λ w → sym (Tail.formula a (fst g (fst to-U w)) (fst tail w) (p w)))
          (V.mark u (snd e))
        common : Common
        common = g , z , silent , mark
        Null = (w : typ W) → fst z (fst g (fst to-U w)) ≡ pt (K 60)
        data₀ : Null → V.Data
        data₀ n = (λ w → view (fst g (fst to-U w)) w (p w) (n w)) , fst e , snd e
        abstract
          computes : (n : Null) → fst mark n ≡ V.read (data₀ n)
          computes n = refl

  module At (reach : Reach) (v : Realization) where
    test : Test (v (3 , tt))
    test = ProbeSeventhSphere.Over.At.vanishes tower v reach
    open At-column (v (3 , tt)) test public

  module Compare (reach : Reach) (v s : Realization) (u : At.Choice reach v)
      (g : U⁺ →∙ Y) (p : Across g) (e : At.Ready reach v g p) where
    private
      pick : (Σ[ r ∈ Third ] Test r) → Common
      pick (r , h) = At-column.By.At-map.common r h u g p e
      run : (a : Realization) → Σ[ r ∈ Third ] Test r
      run a = a (3 , tt) , At.test reach a
      abstract
        same : fst (s (3 , tt)) ≡ fst (v (3 , tt)) → run s ≡ run v
        same h = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → squash₂ _ _)
          (Σ≡Prop (λ _ → squash₂ _ _) {u = s (3 , tt)} {v = v (3 , tt)} h)
    abstract
      common : ∣ fst (s (3 , tt)) ∣₂ ≡ ∣ fst (v (3 , tt)) ∣₂ →
        ∣ At.By.At-map.common reach s u g p e ∣₂ ≡ ∣ At.By.At-map.common reach v u g p e ∣₂
      common h = T.rec (squash₂ ∣ pick (run s) ∣₂ ∣ pick (run v) ∣₂)
        (λ q → cong (λ j → ∣ pick j ∣₂) (same q)) (Iso.fun ST.PathIdTrunc₀Iso h)
