{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.CanonicalFactorGhosts where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; pred-≤-pred; ¬-<-zero)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.CanonicalSphereAdamsTower as Sphere
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.SuppliedStageFiniteness as Finite
import HopfInvariantOne.Continuation.StageSmashRestriction as Ghost

module At (b w : ℕ) (fits : w ≤ b) (t : Canonical.Factor.Continuation b w fits) where
  private
    module F = Canonical.Factor.On b w fits t using (step)
    module S = Sphere.Window.At b w fits 5 using (first)
  lo : ℕ → ℕ
  lo i = Finite.remaining 6 i + b

  abstract
    clear : (j : ℕ) → j < 6 → (d : ℕ) → d ≤ suc (lo j) + w → Kills (F.step j) d
    clear 0 _ = Ghost.At.clear b w fits 5 _ S.first
    clear 1 _ = Ghost.At.clear b w fits 4 _ (t .fst)
    clear 2 _ = Ghost.At.clear b w fits 3 _ (t .snd .fst)
    clear 3 _ = Ghost.At.clear b w fits 2 _ (t .snd .snd .fst)
    clear 4 _ = Ghost.At.clear b w fits 1 _ (t .snd .snd .snd .fst)
    clear 5 _ = Ghost.At.clear b w fits 0 _ (t .snd .snd .snd .snd .fst)
    clear (suc (suc (suc (suc (suc (suc j)))))) no = Empty.rec
      (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred no)))))))
