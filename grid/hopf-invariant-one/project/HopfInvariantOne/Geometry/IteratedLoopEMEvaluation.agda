{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.IteratedLoopEMEvaluation where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ; isProp→isSet)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.SetTruncation as ST
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E
import HopfInvariantOne.Geometry.SuspensionEvaluation as S
import HopfInvariantOne.Geometry.IteratedCounitEMNormalization as Coeff
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedLoopHomotopyShift as Shift
import HopfInvariantOne.Geometry.IteratedLoopShiftNaturality as Natural

module At (r n : ℕ) where
  private
    K = EM∙ ℤ/2
    d = 2 + n
    h = 2 + (r + n)
    module C = E.Coefficients ℤ/2 using (coefficient-hom; EM-homotopy-equivalence)
    module Z = AbGroupStr (ℤ/2 .snd)
    grade : (r n : ℕ) → r + (2 + n) ≡ 2 + (r + n)
    grade 0 n = refl
    grade (suc r) n = cong suc (grade r n)
    native : L.loopObject r (K (r + d)) ≃∙ K d
    native .fst = Coeff.coefficient r d .fst , Coeff.coefficient-is-equiv r d
    native .snd = Coeff.coefficient r d .snd
  coefficient : (Ω^ r) (K h) ≃∙ K d
  coefficient = subst (λ X → X ≃∙ K d)
    (L.loopObject-library r (K (r + d)) ∙ cong (λ j → (Ω^ r) (K j)) (grade r n)) native
  private
    normalization = S.mod2-equivalence-unique (compGroupEquiv (Shift.iterated r n (K h)) (C.EM-homotopy-equivalence (r + n)))
      (compGroupEquiv (πIso coefficient (suc n)) (C.EM-homotopy-equivalence n))
  module On (X : Pointed₀) where
    representative : (X →∙ K h) → (Ω^ r) X →∙ K d
    representative u = ≃∙map coefficient ∘∙ Ω^→ r u
    lower : coHomRed h ℤ/2 X → coHomRed d ℤ/2 ((Ω^ r) X)
    lower = ST.map representative
    private
      point : (u : X →∙ K h) (x : πAb n ((Ω^ r) X) .fst) →
        E.Evaluation.evaluate ℤ/2 (r + n) ST.∣ u ∣₂ .fst (Shift.iterated r n X .fst .fst x)
        ≡ E.Evaluation.evaluate ℤ/2 n ST.∣ representative u ∣₂ .fst x
      point u x = cong (C.coefficient-hom (r + n) .fst) (Natural.iterated-natural-point r n u x)
        ∙ cong (λ h → h .fst (πAbMap n (Ω^→ r u) .fst x)) normalization
        ∙ cong (C.coefficient-hom n .fst) (sym (πAbMap-compose-point n (≃∙map coefficient) (Ω^→ r u) x))
    abstract
      evaluates : (u : coHomRed h ℤ/2 X) (x : πAb n ((Ω^ r) X) .fst) →
        E.Evaluation.evaluate ℤ/2 (r + n) u .fst (Shift.iterated r n X .fst .fst x) ≡ E.Evaluation.evaluate ℤ/2 n (lower u) .fst x
      evaluates = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → Z.is-set _ _)) point
