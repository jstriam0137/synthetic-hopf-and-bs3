{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeTailAlignment where

-- Reading the first five coordinates of the high loop group
-- leaves a 62-connected factor.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.CircleSuspensionStability using (cup-loop)
open import TowerProbe using (G)
open import TowerProbeComparison using (d; entry)
open import MarkedProbeRows using (module A; b; target)
open import MarkedHighNull using (B)
open import ProbeTopMismatch using (join; up)
import ProbeHighResidual as R

module On {W : Pointed₀} (p : W →∙ G) (l : W →∙ B) where
  module D = R.On (A.high ∘∙ p) (target ∘∙ l) using (first; residual; split; tail; track)
  open D public using (residual; tail)
  Match = (w : typ W) (i : Fin 5) →
    fst (entry (3 + fst i)) (fst p w) ≡ fst (b (3 + fst i)) (fst l w)

  abstract
    split : Match → A.high ∘∙ p ≡ join (up ∘∙ residual) (target ∘∙ l)
    split e = D.split read
      where
      read : (u : typ W) (i : Fin 5) → D.track u (D.first i)
      read y (0 , tt) = cong (cup-loop (d 3)) (e y (0 , tt))
      read y (1 , tt) = cong (cup-loop (d 4)) (e y (1 , tt))
      read y (2 , tt) = cong (cup-loop (d 5)) (e y (2 , tt))
      read y (3 , tt) = cong (cup-loop (d 6)) (e y (3 , tt))
      read y (4 , tt) = cong (cup-loop (d 7)) (e y (4 , tt))
