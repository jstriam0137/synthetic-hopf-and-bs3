{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.FourRowSingleAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomHom∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as Grading
import HopfInvariantOne.Continuation.ConvolutionBarHomotopy as H
import HopfInvariantOne.Continuation.BarHeadSingleGenerator as Generator
import HopfInvariantOne.Continuation.FourRowGhostBounds as Bounds

module At (X : ℕ → Pointed₀) (i : (s : ℕ) → X (suc s) →∙ X s)
  (range : Grading.Cutoffs) (w u : ℕ) (room : w ≤ u) (a : w ≤ suc u) where
  private
    module S = H.At X i range w
    module W = Bounds.At X i range w
    module B = W.WindowFive u room
    K : ℕ → _
    K r = coHomRedGr (7 + (u + r)) ℤ/2 (X 0)
    module G = Generator.At.Into range w K

  augmented : (v : S.Row 4 (suc u) a) → S.Lower 4 (suc u) a v → G.Values
  augmented v vv r b = compGroupHom (head r b) (coHomHom∙ (7 + (u + r)) (PointedArrow.quotient (i 0)))
    where head = vv .snd .snd .snd .snd .snd .snd .fst
  value : (v : S.Row 4 (suc u) a) → S.Lower 4 (suc u) a v → K 0 .fst
  value v vv = augmented v vv 0 zero-≤ .fst (Generator.At.generator range)
  conditions : (l v : S.Row 4 (suc u) a) (ll : S.Lower 4 (suc u) a l) (vv : S.Lower 4 (suc u) a v) →
    B.Ghosts → value l ll ≡ value v vv → S.Conditions 4 (suc u) a l v ll vv
  conditions l v ll vv ghosts eq = W.insert 4 (suc u) a l v ll vv (B.data-fit ghosts)
    (G.agree (augmented l ll) (augmented v vv) eq)
