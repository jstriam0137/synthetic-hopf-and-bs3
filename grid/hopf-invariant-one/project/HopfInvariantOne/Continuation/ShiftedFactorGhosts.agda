{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ShiftedFactorGhosts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+-≤; ≤-refl; ≤-sucℕ; ≤-trans)
open import Cubical.Data.Sigma
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.CanonicalSphereConvolutionAugmentation as Canonical
import HopfInvariantOne.Continuation.CanonicalFactorGhosts as Ghosts
import HopfInvariantOne.Continuation.FourRowGhostBounds as Bounds
import HopfInvariantOne.Continuation.ShiftedBarHomotopy as H
import HopfInvariantOne.Continuation.ShiftedBarHomotopyStart as Start

module At (b w : ℕ) (fits : w ≤ suc b) (t : Canonical.Factor.Continuation (suc b) w fits)
  (range : Grading.Cutoffs) (origin : ℕ) where
  private
    module F = Canonical.Factor.On (suc b) w fits t
    module G = Ghosts.At (suc b) w fits t
    module B = Bounds.At F.X F.step range w
    module M = H.At F.X F.step range w origin
  Head : (s k : ℕ) (a : w ≤ k) (v z : M.Row s k a) → M.Lower s k a v → M.Lower s k a z → Type₀
  Head zero k a v z _ _ = Start.At.From.Agrees range origin k w a (M.up a) (F.step 1) (F.step 0) v z
  Head (suc s) k a v z vv zz = Head s (suc k) (M.up a) (vv .fst) (zz .fst) (vv .snd .snd) (zz .snd .snd)
  insert : (s k : ℕ) (a : w ≤ k) (v z : M.Row s k a) (vv : M.Lower s k a v) (zz : M.Lower s k a z) →
    B.Enough s k → Head s k a v z vv zz → M.Conditions s k a v z vv zz
  insert zero k a v z vv zz enough head = enough , head
  insert (suc s) k a v z vv zz (first , last , rest) head =
    first , last , insert s (suc k) (M.up a) (vv .fst) (zz .fst) (vv .snd .snd) (zz .snd .snd) rest head

  bounds : (h : ℕ) → h ≤ b → B.Enough 3 (3 + h)
  bounds h below =
    (λ r e → G.clear 4 (1 , refl) _ (grow 4 e)) ,
    (λ r e → G.clear 2 (3 , refl) _ (≤-trans (grow 5 e) ≤-sucℕ)) ,
    (λ r e → G.clear 3 (2 , refl) _ (grow 5 e)) ,
    (λ r e → G.clear 1 (4 , refl) _ (≤-trans (grow 6 e) ≤-sucℕ)) ,
    (λ r e → G.clear 2 (3 , refl) _ (grow 6 e)) ,
    (λ r e → G.clear 0 (5 , refl) _ (≤-trans (grow 7 e) ≤-sucℕ)) ,
    (λ r e → G.clear 1 (4 , refl) _ (grow 7 e))
    where
    grow : (n : ℕ) {r : ℕ} → r ≤ w → n + (h + r) ≤ n + (b + w)
    grow n e = ≤-+-≤ (≤-refl {m = n}) (≤-+-≤ below e)
