{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FourRowGhostBounds where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Data.Nat.Order using (_≤_; ≤-+-≤; ≤-refl; ≤-sucℕ; ≤-trans)
open import Cubical.Data.Sigma
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Geometry.BoundedConvolutionSixComparison as Window
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H
import HopfInvariantOne.Continuation.ConvolutionBarHomotopyStart as Start

module At (X : ℕ → Pointed₀) (i : (s : ℕ) → X (suc s) →∙ X s) (range : Grading.Cutoffs) (w : ℕ) where
  private module M = H.At X i range w
  Enough : ℕ → ℕ → Type₀
  Enough zero k = (r : ℕ) → r ≤ w → Kills (i 1) (suc (k + r))
  Enough (suc s) k = ((r : ℕ) → r ≤ w → Kills (i (2 + s)) (suc (k + r))) ×
    ((r : ℕ) → r ≤ w → Kills (i s) (2 + (k + r))) × Enough s (suc k)
  Head : (s k : ℕ) (a : w ≤ k) (l v : M.Row s k a) → M.Lower s k a l → M.Lower s k a v → Type₀
  Head zero k a l v _ _ = Start.At.From.Agrees range k w a (M.up a) (i 1) (i 0) l v
  Head (suc s) k a l v ll vv = Head s (suc k) (M.up a) (ll .fst) (vv .fst) (ll .snd .snd) (vv .snd .snd)

  insert : (s k : ℕ) (a : w ≤ k) (l v : M.Row s k a) (ll : M.Lower s k a l) (vv : M.Lower s k a v) →
    Enough s k → Head s k a l v ll vv → M.Conditions s k a l v ll vv
  insert zero k a l v ll vv enough head = enough , head
  insert (suc s) k a l v ll vv (f , g , rest) head = f , g ,
    insert s (suc k) (M.up a) (ll .fst) (vv .fst) (ll .snd .snd) (vv .snd .snd) rest head

  module WindowFive (u : ℕ) (room : w ≤ u) where
    private module W = Window.Window u w room
    Ghosts = (s : ℕ) → s ≤ 5 → (d : ℕ) → d ≤ W.upper s → Kills (i s) d
    data-fit : Ghosts → Enough 4 (suc u)
    data-fit ghosts =
      (λ r b → ghosts 5 (0 , refl) _ (grow 2 b)) ,
      (λ r b → ghosts 3 (2 , refl) _ (≤-trans (grow 3 b) ≤-sucℕ)) ,
      (λ r b → ghosts 4 (1 , refl) _ (grow 3 b)) ,
      (λ r b → ghosts 2 (3 , refl) _ (≤-trans (grow 4 b) ≤-sucℕ)) ,
      (λ r b → ghosts 3 (2 , refl) _ (grow 4 b)) ,
      (λ r b → ghosts 1 (4 , refl) _ (≤-trans (grow 5 b) ≤-sucℕ)) ,
      (λ r b → ghosts 2 (3 , refl) _ (grow 5 b)) ,
      (λ r b → ghosts 0 (5 , refl) _ (≤-trans (grow 6 b) ≤-sucℕ)) ,
      (λ r b → ghosts 1 (4 , refl) _ (grow 6 b))
      where
      grow : (n : ℕ) {r : ℕ} → r ≤ w → (n + u) + r ≤ (n + u) + w
      grow n b = ≤-+-≤ ≤-refl b
