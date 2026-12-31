{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeBeforeSeven where

-- Only the mismatches in degrees 51, 53 and 59 are imposed here.
-- The higher mismatch lives in a separate highly connected factor.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import SuspendedProjectiveClass using (K)
open import TowerProbe using (G)
import TowerProbeComparison as E
open E using (pair; column) public

Y = Product∙ (K 51) (Product∙ (K 53) (K 59))
q : E.X →∙ Y
q = pair (column 3) (pair (column 5) (column 6))

module From (U : Pointed₀) (p : U →∙ G) where
  open E.From U p public using (D; to-X)
  f = q ∘∙ to-X
  W = fiber∙ f
  r : W →∙ D
  r = fst , refl
  to-U : W →∙ U
  to-U = (fst , refl) ∘∙ r
  to-G = p ∘∙ to-U
  χ : W →∙ E.I.Z
  χ = (snd , refl) ∘∙ r
  line = pair χ (TowerProbe.v ∘∙ to-G)
