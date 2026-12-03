{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.SmashStaircaseCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Pushout.Base using (inl; inr)
open import Cubical.Algebra.Group.Morphisms using (isSurjective)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.SmashStaircaseProjections as Proj
import HopfInvariantOne.Geometry.Staircase as Stair
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
import HopfInvariantOne.Continuation.CofiberArmCriterion as Arms
import HopfInvariantOne.Continuation.PushoutResidualRestriction as MV

module At (F G : ℕ → Pointed₀)
  (f : (i : ℕ) → F (suc i) →∙ F i)
  (g : (j : ℕ) → G (suc j) →∙ G j) (d : ℕ) where

  private
    module P = Proj.Construction F G f g
    module V = P.S.V
    module S = V.S
    module E = Exact.Functor ℤ/2 (suc d)
    open Stair.Grid P.S.grid renaming (horizontal to h; vertical to v)
    module C (n i j : ℕ) = Exact.Exact (V.step n i j) ℤ/2 (suc d)

  Face : ℕ → ℕ → Type₀
  Face i j = isSurjective (coHomHom∙ {G = ℤ/2} (suc d) (P.quotients i j))

  -- The first factor labels the leading vertex. The second runs
  -- through the strictly shorter tail at the same cohomological degree.
  Faces Overlaps : ℕ → ℕ → ℕ → Type₀
  Faces zero i j = Face i j
  Faces (suc n) i j = Face i (suc (n + j)) × Faces n (suc i) j
  Overlaps zero i j = Unit
  Overlaps (suc n) i j = Kills (v (suc i) (suc (n + j))) d × Overlaps n (suc i) j

  Onto : ℕ → ℕ → ℕ → Type₀
  Onto n i j = isSurjective (C.quotient-pullback n i j)

  private
    initial : (i j : ℕ) → Face i j → Onto 0 i j
    initial i j face a = PT.map (λ { (x , eq) → coHomFun∙ _ pr x ,
      (E.compose q pr x ∙ E.homotopy (pr ∘∙ q) (P.quotients i j)
        (P.computes 0 i j tt tt) x ∙ eq) }) (face a)
      where
      pr = P.layer-projection 0 i j tt
      q = C.C.quotient 0 i j

    module Successor (n i j : ℕ) where
      k = suc (n + j)
      private
        module N = P.P.Next n i j
        module T = N.Q
        module A = Arms.At (V.step (suc n) i j) (S.first (suc n) i j) (S.tail n i j) (suc d)
        module Cell = A.Split (≃∙map (P.S.cell-equivalence i k) ∘∙ T.left-projection) T.right-projection
          (P.quotients i k) (C.C.quotient n (suc i) j)
          (λ x → cong (≃∙map (P.S.cell-equivalence i k) .fst) (T.left-normal-form (inl x)) ∙ P.selected-cell-computation i k x)
          (λ x → cong (≃∙map (P.S.cell-equivalence i k) .fst) (T.left-normal-form (inr x)) ∙ P.S.cell-equivalence i k .snd)
          (λ x → T.right-normal-form (inl x)) (λ x → T.right-normal-form (inr x))
        module B = V.Next n i j (V.step n (suc i) j) (V.step-first n (suc i) j)

      step : Face i k → Onto n (suc i) j → Kills (v (suc i) k) d → Onto (suc n) i j
      step face tail vanish = C.zero-restriction-surjective-quotient (suc n) i j
        (Cell.kill face tail (MV.Along.residual
          (h i (suc k)) (S.first (suc n) (suc i) j ∘∙ v (suc i) k)
          (h i k) (S.first n (suc i) j ∘∙ v (suc i) (n + j))
          (v (suc i) k) (v i k) (V.step n (suc i) j)
          (sym (square i k)) B.right-square d vanish))

  onto : (n i j : ℕ) → Faces n i j → Overlaps n i j → Onto n i j
  onto zero i j face _ = initial i j face
  onto (suc n) i j (first , tail) (vanish , rest) =
    Successor.step n i j first (onto n (suc i) j tail rest) vanish

  kills : (n i j : ℕ) → Faces n i j → Overlaps n i j → Kills (V.step n i j) (suc d)
  kills n i j faces overlaps = C.surjective-quotient-zero-restriction n i j (onto n i j faces overlaps)
