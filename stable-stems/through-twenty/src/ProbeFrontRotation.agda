{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeFrontRotation where

-- Control the extra degree-60 direction by projecting to an earlier
-- stage on which the entire residual is constant.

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
open import ProbeTopMismatch using (connected) renaming (A to Tail)
import PointedResidualContract
import ProbeResidualSpace
import ProbeFrontCapture
import MarkedLowStage

private
  abstract
    reverse : {X L : Pointed₀} (q : X →∙ L) (u : typ (Ω L)) →
      Path (typ (fiber∙ q)) (pt X , snd q ∙ sym u) (fst (boundary q) u)
    reverse q u = ΣPathP (refl , sym (symDistr u (sym (snd q))))

module Over (X : Pointed₀) (o : Observations X (coordinates P3)) where
  open MarkedLowStage.Over X o using (low; cut; module C)
  b : M →∙ C.next
  b = boundary C.F.q ∘∙ axis

  module At (β : Tail →∙ fiber∙ low)
    {D : Pointed₀} (cD : isConnected 3 (typ D)) (j : X →∙ D)
    (base : (a : typ Tail) → fst j (fst (fst β a)) ≡ pt D)
    (cC : isConnected 3 (typ C.next)) (z : C.next →∙ K 60)
    (test : (g : S₊∙ 60 →∙ C.next) →
      ∣ j ∘∙ ((C.p ∘∙ C.projection) ∘∙ g) ∣₂ ≡ ∣ const∙ _ _ ∣₂ → ∣ z ∘∙ g ∣₂ ≡ ∣ const∙ _ _ ∣₂) where
    private module R = ProbeResidualSpace.Over.From X o Tail connected β using (Z; connected; ρ; σ)
    module V₀ = ProbeFrontCapture.Over.From X o Tail connected β using (turn; onto)
    private
      p = C.p ∘∙ C.projection
      module Contr (m : typ M) = PointedResidualContract.Over (j ∘∙ p) z cD
        (isConnectedSubtr 2 1 cC) (λ g e → test g (cong ∣_∣₂ (sym (∘∙-assoc j p g)) ∙ e))
        {A = typ I.Z} {Y = R.Z} (λ a → fst (snd a)) (isConnectedSubtr 62 2 (isConnectedKn 62))
        R.connected (λ _ → pt D) (λ a → R.ρ (a , m)) (λ a → base (fst a)) using (contract)

    Choice = Σ[ s ∈ R.Z ] R.σ s ≡ pt C.next

    turn : (y : typ C.next) (a : typ Tail) → fst cut y ≡ fst β a → typ M
    turn y a e = V₀.turn y a e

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
      collapse u s m = Contr.contract m (fst u) s ∙ cong (fst z) (right u m)

      formula : Choice → Formula
      formula u y a e = cong (fst z) (sym (snd v))
        ∙ collapse u (fst (fst v)) (turn y a e)
        where
        v : Σ[ r ∈ R.Z × typ M ] R.ρ r ≡ y
        v = V₀.onto y a e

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
        v = V₀.onto y a e

      fixed : (a b : Choice) → ∣ formula a ∣₂ ≡ ∣ formula b ∣₂
      fixed a b = T.rec (squash₂ _ _) (cong (λ u → ∣ formula u ∣₂))
        (inhabited (isConnectedPath 1 enough a b))

    exists : T.∥ Choice ∥₁
    exists = inhabited (isConnectedSubtr 1 1 enough)

    component : ∥ Formula ∥₂
    component = T.rec→Set squash₂ (λ d → ∣ formula d ∣₂) fixed exists
