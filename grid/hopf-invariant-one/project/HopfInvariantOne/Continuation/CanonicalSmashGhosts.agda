{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalSmashGhosts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; suc-≤-suc; pred-≤-pred;
  splitℕ-≤; ≤-+-cancelˡ; ≤SumLeft; ≤-sucℕ)
import Cubical.Data.Sum as Sum
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Serre.SmashConnected using (smash-connected; connected-down)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.CanonicalStageFiniteness as Finite
import HopfInvariantOne.Continuation.CanonicalFactorGhosts as Factor
import HopfInvariantOne.Continuation.ConnectedReducedRestriction as Red
import HopfInvariantOne.Continuation.BoundedSmashRestriction as Ghost
import HopfInvariantOne.Continuation.FiniteCohomologyColumns as Columns

module At (b c w : ℕ) (fits : w ≤ b) (fits′ : w ≤ c)
  (s : Canonical.Factor.Continuation b w fits) (t : Canonical.Factor.Continuation c w fits′) where
  private
    module F = Canonical.Factor.On b w fits s using (X)
    module G = Canonical.Factor.On c w fits′ t using (X; step)
    module L = Factor.At b w fits s using (lo)
    module R = Factor.At c w fits′ t using (lo; clear)
    module CF = Finite.At b w fits s using (connected)
    module CG = Finite.At c w fits′ t using (connected; ordinary)

  module AtPair (i j : ℕ) (inside : j < 6) where
    private
      X = F.X i
      Y = G.X j
      n = L.lo i
      m = R.lo j
      f = idfun∙ X ⋀→∙ G.step j
      top = suc m + w
      connectedY = connected-down 2 (2 + m) (≤SumLeft {n = 2}) (CG.connected j)
    abstract
      kills : (d : ℕ) → d ≤ n + suc top → Kills f d
      kills d bound with splitℕ-≤ (suc n) d
      ... | Sum.inr small = Red.At.restriction (X ⋀∙ Y) ℤ/2 d
        (connected-down (2 + d) (suc (suc n + suc m))
          (suc-≤-suc (suc-≤-suc (≤-trans (pred-≤-pred small) (≤SumLeft {n = n} {k = suc m}))))
          (smash-connected X Y n m (CF.connected i) (CG.connected j))) f
      ... | Sum.inl (r , p) = subst (Kills f) eq (λ u → PT.rec (ST.squash₂ _ _) (λ basis →
        Ghost.On.At.kills (G.step j) X n r (CF.connected i) basis
          (λ q le → R.clear j inside q (≤-trans le excess)) u)
        (Columns.At.columns Y r connectedY (λ q le → CG.ordinary j q (≤-trans le excess))))
        where
        eq : n + suc r ≡ d
        eq = +-comm n (suc r) ∙ sym (+-suc r n) ∙ p
        excess : r ≤ top
        excess = pred-≤-pred (≤-+-cancelˡ {k = n} (subst (_≤ n + suc top) (sym eq) bound))
