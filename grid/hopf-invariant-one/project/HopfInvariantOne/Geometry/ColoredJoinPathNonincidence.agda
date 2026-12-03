{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.ColoredJoinPathNonincidence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.FinData.Base as F
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import HopfInvariantOne.Geometry.ColoredJoinCochain using (Loops)
import HopfInvariantOne.Geometry.ColoredJoinCochainMissing as M
import HopfInvariantOne.Geometry.ColoredJoinTotalIncidence as H
open import HopfInvariantOne.Geometry.ColoredJoinTotalBoundary using (disk-arrow)
import HopfInvariantOne.Geometry.ColoredJoinParameterCells as L
import HopfInvariantOne.Geometry.ColoredJoinParameterFaces as P

private
  abstract
    miss : (m s : ℕ) (u : L.Label m s) (v : L.Label m (suc s))
      (none : (i : F.Fin (suc (suc s))) → u ≡ P.selected v i .fst → ⊥) (Y : Type₀) (z : L.Values Y v)
      → M.Miss (L.colors m Y) s (L.cell-label Y u) (P.native Y v z)
    miss m s u v none Y z i eq = none i (isoFunInjective (P.labels m s Y) u (P.selected v i .fst)
      (eq ∙ cong fst (P.native-deletion Y v i z)))

module At (B : Type₀) (b₀ : B) (m s d : ℕ) (u : L.Label m s) (v : L.Label m (suc s))
  (G : AbGroup ℓ-zero) (ψ : L.At.Total B b₀ u → typ (Loops s (EM∙ G d))) where
  PathTo : B → Type₀
  PathTo b = b₀ ≡ b
  native = λ (x : L.At.Total B b₀ v) → P.native (PathTo (x .fst)) v (x .snd)
  label = λ (b : B) → L.cell-label (PathTo b) u
  φ : (b : B) → L.Values (PathTo b) u → typ (Loops s (EM∙ G d))
  φ b z = ψ (b , z)
  module X = H.At B (λ b → L.colors m (PathTo b)) s d label G φ (L.At.Total B b₀ v) fst native
    using (actual; nonincident)
  abstract
    vanishes : ((i : F.Fin (suc (suc s))) → u ≡ P.selected v i .fst → ⊥) → X.actual ≡ 0ₕ∙ (suc d) {G = G} {A = cofib∙ (disk-arrow (L.At.Total B b₀ v) s .fst)}
    vanishes none = X.nonincident (λ x → miss m s u v none (PathTo (x .fst)) (x .snd))
