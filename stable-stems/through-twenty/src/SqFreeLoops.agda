{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SqFreeLoops where

-- Stability of the squares on loops with arbitrary basepoints.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (ΩEM+1→EM; Iso-EM-ΩEM+1)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺; Sq⁺-additive)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; Sq⁺-loop-point)
open import HopfInvariantOne.Geometry.SuspensionNormalization using (cup-loop-standard)
import EMFreeLoops
module L (n : ℕ) = EMFreeLoops.At ℤ/2 n

module At (n i : ℕ) where
  private module Action = L.Map (n + i) ℤ/2 n (Sq⁺∙ (suc n) i) (Sq⁺-additive (suc n) i)
  abstract
    standard : (a : EM ℤ/2 n) → Action.loop a ≡ Sq⁺ n i a
    standard a = cong (ΩEM+1→EM (n + i))
        (cong (fst (Ω→ (Sq⁺∙ (suc n) i))) (λ j → fst (cup-loop-standard n (~ j)) a)
         ∙ Sq⁺-loop-point n i a
         ∙ (λ j → fst (cup-loop-standard (n + i) j) (Sq⁺ n i a)))
      ∙ Iso.ret (Iso-EM-ΩEM+1 (n + i)) _

    loop : {x : EM ℤ/2 (suc n)} (p : x ≡ x) →
      L.val (n + i) (cong (Sq⁺ (suc n) i) p) ≡ Sq⁺ n i (L.val n p)
    loop p = Action.formula p ∙ standard _

    tracks : {x y : EM ℤ/2 (suc n)} (p q : x ≡ y) →
      L.val (n + i) (sym (cong (Sq⁺ (suc n) i) p) ∙ cong (Sq⁺ (suc n) i) q)
        ≡ Sq⁺ n i (L.val n (sym p ∙ q))
    tracks p q = Action.compare p q ∙ standard _
