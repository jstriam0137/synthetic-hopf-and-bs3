{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module ProbeBlend where

-- Pair the suspended complex probe with the chosen character on
-- the auxiliary fibre. On classes from G their restrictions are
-- the two specified linear forms.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import TowerProbe using (G; ip; iv)
open import TowerProbeFibres using (U₀; p; j)
open import ProbeHighRestriction using (iₚ; iᵥ)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import SteenrodCoefficient using (module B)
import ProbeCharacters as D
import TowerProbeLines as A
import TowerProbeSecond as V
import TowerProbeFibreReadings as F
import TowerProbeRange as R

χ : AbGroupHom (H U₀ 63) Scalars
χ = addGroupHom (H U₀ 63) Scalars (compGroupHom (coHomHom∙ 63 iₚ) A.χ)
  (compGroupHom (coHomHom∙ 63 iᵥ) D.χ)

χ₀ : AbGroupHom (H G 63) Scalars
χ₀ = addGroupHom (H G 63) Scalars (compGroupHom (coHomHom∙ 63 ip) A.χ)
  (compGroupHom (coHomHom∙ 63 iv) V.χv)

private module N = Functor ℤ/2 63 using (compose; homotopy)

abstract
  restrict : (z : fst (H (K 51) 63)) → fst D.χ (coHomFun∙ 63 j z) ≡ fst V.χv z
  restrict = V.unique D.λ′ D.value831 D.value102 D.value84 D.value921 D.value93 D.value111 D.value12

  blend : (z : fst (H G 63)) → fst χ (coHomFun∙ 63 p z) ≡ fst χ₀ z
  blend z = cong₂ B._+_
    (cong (fst A.χ) (N.compose iₚ p z ∙ N.homotopy (p ∘∙ iₚ) ip (λ _ → refl) z))
    (cong (fst D.χ) (N.compose iᵥ p z ∙ N.homotopy (p ∘∙ iᵥ) (iv ∘∙ j) (λ _ → refl) z
      ∙ sym (N.compose j iv z)) ∙ restrict (coHomFun∙ 63 iv z))
