{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.BoundedWindowLayerExact where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; suc-≤-suc; pred-≤-pred; zero-≤; ≤-refl; ≤-sucℕ; ≤-predℕ; ¬-<-zero)
import Cubical.Data.Empty as Empty
open import HopfInvariantOne.Geometry.SphereSmashProjectionNull using (Kills)
import HopfInvariantOne.Geometry.StageCohomologyInduction as Stage
import HopfInvariantOne.Geometry.BoundedConvolutionSixComparison as Window
import HopfInvariantOne.Continuation.FirstMixedWindow as First
import HopfInvariantOne.Continuation.ConsecutiveRestrictionExact as Later

module At (u w : ℕ) (fits : w ≤ u) (X : ℕ → Pointed₀) (f : (s : ℕ) → X (suc s) →∙ X s) where
  private
    module B = Window.Window u w fits using (upper; descending)
    module W = Stage.ModTwo.W X f 5 B.upper B.descending using (AugmentationExact; HigherExact)

    decrease : (r s : ℕ) → B.upper (r + s) ≤ B.upper s
    decrease zero s = ≤-refl
    decrease (suc r) s = ≤-trans (B.descending (r + s)) (decrease r s)

    positive : {s : ℕ} → s ≤ 5 → 1 ≤ B.upper s
    positive {s} (r , eq) = ≤-trans (suc-≤-suc zero-≤)
      (subst (λ n → B.upper n ≤ B.upper s) eq (decrease r s))

    shifted : (N d : ℕ) → 1 ≤ N → d ≤ predℕ (predℕ N) → suc d ≤ N
    shifted zero d pos bound = Empty.rec (¬-<-zero pos)
    shifted (suc N) d pos bound = suc-≤-suc (≤-trans bound ≤-predℕ)

  Ghosts = (s : ℕ) → s ≤ 5 → (d : ℕ) → d ≤ B.upper s → Kills (f s) d

  augmentation : Ghosts → W.AugmentationExact
  augmentation vanish ok d le = First.Exact.from-kills (f 1) (f 0) d (vanish 1 ok d le)

  higher : Ghosts → W.HigherExact
  higher vanish s ok d le = Later.At.exact (f (suc (suc s))) (f (suc s)) (f s) d
    (vanish (suc (suc s)) ok d le) (vanish s old (suc d) (shifted (B.upper s) d (positive old) le))
    where old = ≤-trans ≤-sucℕ (≤-trans ≤-sucℕ ok)
