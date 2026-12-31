{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeTailRotation where

-- The three remaining loops account for the entire degree-60
-- observation, now by an actual path after a connected auxiliary
-- choice. The sphere-kernel hypothesis is local to the fourth stage.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (symDistr)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.HITs.SetTruncation using (∣_∣₂; ∥_∥₂; squash₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.Data.Nat using (ℕ)
open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (K; coordinates; module I)
open import ProbeRotationColumns using (M; axis)
open import MarkedAdjointBoundary using (boundary)
open import ProbeHighResidual using (Tail; connected)
import PointedResidualContract
import ProbeResidualSpace
import MarkedLowStage

private
  abstract
    reverse : {X L : Pointed₀} (q : X →∙ L) (u : typ (Ω L)) →
      Path (typ (fiber∙ q)) (pt X , snd q ∙ sym u) (fst (boundary q) u)
    reverse q u = ΣPathP (refl , sym (symDistr u (sym (snd q))))

    high : isConnected 62 (typ Tail × typ I.Z)
    high = connected-sigma 62 connected (λ _ → isConnectedSubtr 62 2 (isConnectedKn 62))

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open MarkedLowStage.Over X o using (low; cut; module C)
  b : M →∙ C.next
  b = boundary C.F.q ∘∙ axis

  module At (β : Tail →∙ fiber∙ low) (cB : isConnected 3 (typ C.B))
    (cC : isConnected 3 (typ C.next)) (z : C.next →∙ K 60)
    (test : (g : S₊∙ 60 →∙ C.next) →
      ∣ C.projection ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ z ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂) where
    module R = ProbeResidualSpace.Over.From X o Tail (isConnectedSubtr 61 1 connected) β
    private
      π : R.Z → typ Tail × typ I.Z
      π (a , s , h) = a , s
      base : typ Tail × typ I.Z → typ C.B
      base (a , s) = fst (fst β a) , s

      module D (m : typ M) = PointedResidualContract.Over C.projection z cB
        (isConnectedSubtr 2 1 cC) test π high R.connected base (λ a → R.ρ (a , m)) (λ _ → refl)

    Choice = Σ[ s ∈ R.Z ] R.σ s ≡ pt C.next

    turn : (y : typ C.next) (a : typ Tail) → fst cut y ≡ fst β a → typ M
    turn y a e = snd (fst (R.onto y a e))

    Formula = (y : typ C.next) (a : typ Tail) (e : fst cut y ≡ fst β a) →
      fst z y ≡ fst z (fst b (turn y a e))

    abstract
      enough : isConnected 2 Choice
      enough = connected-sigma 2 (isConnectedSubtr 2 59 R.connected)
        (λ _ → isConnectedPath 2 cC _ _)

      right : (u : Choice) (m : typ M) → R.ρ (fst u , m) ≡ fst b m
      right (s , h) m = cong (λ u → ProbeResidualSpace.Over.rotate X o u m) h
        ∙ reverse C.F.q (fst axis m)

      collapse : (u : Choice) (s : R.Z) (m : typ M) → fst z (R.ρ (s , m)) ≡ fst z (fst b m)
      collapse u s m = D.contract m (fst u) s ∙ cong (fst z) (right u m)

      formula : Choice → Formula
      formula u y a e = cong (fst z) (sym (snd v))
        ∙ collapse u (fst (fst v)) (turn y a e)
        where
        v : Σ[ r ∈ R.Z × typ M ] R.ρ r ≡ y
        v = R.onto y a e

      -- The *same* rotation controls all lower readings. In this
      -- range the residual space alone kills the extra term.
      below : (n : ℕ) (f : C.next →∙ K n) (l : isOfHLevel 61 (typ (K n))) →
        Choice → (y : typ C.next) (a : typ Tail) (e : fst cut y ≡ fst β a) →
        fst f y ≡ fst f (fst b (turn y a e))
      below n f l u y a e = cong (fst f) (sym (snd v))
        ∙ cong (λ t → fst t (fst (fst v)))
          (isConnected→∙ {A = R.Z , fst u} {B = typ (K n) , fst f (R.ρ (fst u , turn y a e))} 61 0 R.connected l
            ((λ t → fst f (R.ρ (t , turn y a e))) , refl) (const∙ _ _))
        ∙ cong (fst f) (right u (turn y a e))
        where
        v : Σ[ r ∈ R.Z × typ M ] R.ρ r ≡ y
        v = R.onto y a e

      fixed : (a b : Choice) → ∣ formula a ∣₂ ≡ ∣ formula b ∣₂
      fixed a b = T.rec (squash₂ _ _) (cong (λ u → ∣ formula u ∣₂))
        (inhabited (isConnectedPath 1 enough a b))

    exists : T.∥ Choice ∥₁
    exists = inhabited (isConnectedSubtr 1 1 enough)

    component : ∥ Formula ∥₂
    component = T.rec→Set squash₂ (λ d → ∣ formula d ∣₂) fixed exists
