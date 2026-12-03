{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.CanonicalLoopedAdamsStage where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-+ˡ)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; EMProduct; evaluation)
import HopfInvariantOne.Geometry.FiniteAdamsStages as Stages
import HopfInvariantOne.Geometry.FiniteAdamsTowerNaturality as Natural
import HopfInvariantOne.Geometry.LoopedFiniteEMComparisonLift as Loop
open EMCoordinates

-- A lift between actual stages.  The target bottom degree is larger by r.
module Window (base r w v : ℕ) (source-room : w ≤ base) (target-room : v ≤ base + r)
  (narrow : v ≤ w) where
  private
    module S = Stages.Window base w source-room using (Layer)
    module T = Stages.Window (base + r) v target-room using (Layer)
    module N = Natural.Window base w source-room using (module Layer)

  module At {h : ℕ} {X Y : Pointed₀} (s : S.Layer h X) (t : T.Layer h Y) where
    private
      module A = S.Layer s using (module S)
      module B = T.Layer t using (L; obs; offset; degree; within; module S)
    lower : EMCoordinates
    count lower = count B.L
    degree lower j = (2 + (h + base)) + B.offset j

    bound : Natural.Below lower ((2 + (h + base)) + w)
    bound j = ≤-+ˡ {k = 2 + (h + base)} (≤-trans (B.within j) narrow)

    degree-match : (j : _) → degree (Loop.raise-by r lower) j ≡ degree B.L j
    degree-match j = +-assoc r ((2 + h) + base) (B.offset j)
      ∙ cong (_+ B.offset j) (+-comm r ((2 + h) + base) ∙ sym (+-assoc (2 + h) base r))
      ∙ B.degree j

    coordinates : EMProduct lower ≡ (Ω^ r) (EMProduct B.L)
    coordinates = Loop.looped-coordinates r lower ∙ cong (λ l → (Ω^ r) (EMProduct l)) match
      where
      match : Loop.raise-by r lower ≡ B.L
      count (match i) = count B.L
      degree (match i) j = degree-match j i

    abstract
      choose : (u : X →∙ (Ω^ r) Y)
        → PT.∥ Σ[ f ∈ (A.S.next →∙ (Ω^ r) B.S.next) ]
          Ω^→ r B.S.projection ∘∙ f ≡ u ∘∙ A.S.projection ∥₁
      choose u = Loop.Step.Into.choose A.S.projection lower (N.Layer.kills s lower bound)
        r (evaluation B.obs) u coordinates
