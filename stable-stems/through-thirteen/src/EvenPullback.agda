{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvenPullback where

-- The pinch representative of degree two acts by zero on the
-- reduced mod-two cohomology in the degree of the sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Gr≅πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import StemSeven.Cyclic120 using (module Chart)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Coeff

module At (n : ℕ) where
  private
    N = suc (suc n)
    G = π'Gr (suc n) (EM∙ ℤ/2 N)

    abstract
      coefficients : GroupEquiv (ℤGroup/ 2) G
      coefficients = invGroupEquiv (compGroupEquiv
        (GroupIso→GroupEquiv (π'Gr≅πGr (suc n) (EM∙ ℤ/2 N)))
        (Coeff.Coefficients.EM-homotopy-equivalence ℤ/2 n))

  abstract
    zero : (x : coHomRed N ℤ/2 (S₊∙ N)) → coHomFun∙ N (degree (suc n) 2) x ≡ 0ₕ∙ N
    zero = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      source-degree (suc n) 2 u ∙ Chart.period 1 G coefficients ST.∣ u ∣₂
