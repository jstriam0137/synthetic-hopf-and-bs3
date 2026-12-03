{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SuspensionEvaluation where

-- Audit B.2: the actual additive cohomology suspension preserves
-- evaluation against the actual suspension of a homotopy class.  F₂
-- coefficient normalization is proved using uniqueness of its pointed
-- self-equivalence, rather than supplied as an extra comparison input.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso; toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (module coHomRedℤ)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopShiftNaturality
open import HopfInvariantOne.Geometry.SuspensionNormalization using (standard-loop-equivalence; standard-suspension)
open import HopfInvariantOne.Geometry.EMModTwoRigidity using (EM-mod2-self-equivalence-identity)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval

module K = Eval.Coefficients ℤ/2
module E (n : ℕ) = Eval.Evaluation ℤ/2 n

mod2-equivalence-unique : {G : AbGroup ℓ-zero} (e f : AbGroupEquiv G ℤ/2)
  → GroupEquiv→GroupHom e ≡ GroupEquiv→GroupHom f
mod2-equivalence-unique e f = GroupHom≡ (funExt λ x →
  sym (cong (λ h → h .fst (e .fst .fst x)) rigid)
  ∙ cong (f .fst .fst) (retEq (e .fst) x))
  where
  composite = compGroupEquiv (invGroupEquiv e) f
  rigid = EM-mod2-self-equivalence-identity 0
    (composite .fst , IsGroupHom.pres1 (composite .snd))

inverse-loop : (d : ℕ) → Ω (EM∙ ℤ/2 (suc d)) ≃∙ EM∙ ℤ/2 d
inverse-loop d = invEquiv∙ (standard-loop-equivalence d)

loop-coefficient-normalization : (n : ℕ)
  → compGroupHom (GroupEquiv→GroupHom (homotopy-loop-shift-one n (EM∙ ℤ/2 (3 + n))))
      (K.coefficient-hom (suc n))
    ≡ compGroupHom (πAbMap n (≃∙map (inverse-loop (2 + n)))) (K.coefficient-hom n)
loop-coefficient-normalization n = mod2-equivalence-unique
  (compGroupEquiv (homotopy-loop-shift-one n (EM∙ ℤ/2 (3 + n)))
    (K.EM-homotopy-equivalence (suc n)))
  (compGroupEquiv (πIso (inverse-loop (2 + n)) (suc n)) (K.EM-homotopy-equivalence n))

representative-suspension : {X : Pointed₀} (d : ℕ)
  → (X →∙ EM∙ ℤ/2 d) → Susp∙ (typ X) →∙ EM∙ ℤ/2 (suc d)
representative-suspension d u = coHomRedℤ.toSusp-coHomRed {G = ℤ/2} d u

private
  suspension-adjoint : {X : Pointed₀} (d : ℕ) (u : X →∙ EM∙ ℤ/2 d)
    → representative-suspension d u
      ≡ Iso.fun ΩSuspAdjointIso (≃∙map (standard-loop-equivalence d) ∘∙ u)
  suspension-adjoint d u = →∙Homogeneous≡ (isHomogeneousEM (suc d))
    (funExt λ { north → refl ; south → refl ; (merid a i) → refl })

  loop-suspension-unit : {X : Pointed₀} (d : ℕ) (u : X →∙ EM∙ ℤ/2 d)
    → Ω→ (representative-suspension d u) ∘∙ toSuspPointed X
      ≡ ≃∙map (standard-loop-equivalence d) ∘∙ u
  loop-suspension-unit d u = →∙Homogeneous≡ (isHomogeneousPath _ _) refl
    ∙ cong (Iso.inv ΩSuspAdjointIso) (suspension-adjoint d u)
    ∙ Iso.ret ΩSuspAdjointIso (≃∙map (standard-loop-equivalence d) ∘∙ u)

  inverse-loop-suspension-unit : {X : Pointed₀} (d : ℕ) (u : X →∙ EM∙ ℤ/2 d)
    → ≃∙map (inverse-loop d) ∘∙ (Ω→ (representative-suspension d u) ∘∙ toSuspPointed X) ≡ u
  inverse-loop-suspension-unit d u = →∙Homogeneous≡ (isHomogeneousEM d)
    (funExt λ a → cong (inverse-loop d .fst .fst)
      (cong (λ h → h .fst a) (loop-suspension-unit d u))
      ∙ retEq (standard-loop-equivalence d .fst) (u .fst a))

homotopy-suspension : (n : ℕ) (X : Pointed₀)
  → AbGroupHom (πAb n X) (πAb (suc n) (Susp∙ (typ X)))
homotopy-suspension n X = compGroupHom (πAbMap n (toSuspPointed X))
  (GroupEquiv→GroupHom (homotopy-loop-shift-one n (Susp∙ (typ X))))

representative-evaluation : {X : Pointed₀} (n : ℕ) (u : X →∙ EM∙ ℤ/2 (2 + n))
  (x : πAb n X .fst)
  → E.evaluate (suc n) ST.∣ representative-suspension (2 + n) u ∣₂ .fst
      (homotopy-suspension n X .fst x)
    ≡ E.evaluate n ST.∣ u ∣₂ .fst x
representative-evaluation {X = X} n u x =
  cong (K.coefficient-hom (suc n) .fst)
    (sym (loop-shift-natural-point n sigma (πAbMap n (toSuspPointed X) .fst x)))
  ∙ cong (λ h → h .fst (πAbMap n (Ω→ sigma) .fst (πAbMap n (toSuspPointed X) .fst x)))
    (loop-coefficient-normalization n)
  ∙ cong (K.coefficient-hom n .fst)
    (cong (πAbMap n (≃∙map (inverse-loop (2 + n))) .fst)
      (sym (πAbMap-compose-point n (Ω→ sigma) (toSuspPointed X) x))
      ∙ sym (πAbMap-compose-point n (≃∙map (inverse-loop (2 + n))) (Ω→ sigma ∘∙ toSuspPointed X) x)
      ∙ cong (λ h → πAbMap n h .fst x) (inverse-loop-suspension-unit (2 + n) u))
  where
  sigma = representative-suspension (2 + n) u

suspension-evaluation : {X : Pointed₀} (n : ℕ) (u : coHomRed (2 + n) ℤ/2 X)
  (x : πAb n X .fst)
  → E.evaluate (suc n) (standard-suspension (2 + n) .fst u) .fst
      (homotopy-suspension n X .fst x)
    ≡ E.evaluate n u .fst x
suspension-evaluation n = ST.elim
  (λ _ → isSetΠ λ _ → isOfHLevelPath 2 (AbGroupStr.is-set (ℤ/2 .snd)) _ _)
  (representative-evaluation n)

suspension-evaluation-hom : {X : Pointed₀} (n : ℕ) (u : coHomRed (2 + n) ℤ/2 X)
  → compGroupHom (homotopy-suspension n X) (E.evaluate (suc n) (standard-suspension (2 + n) .fst u))
    ≡ E.evaluate n u
suspension-evaluation-hom n u = GroupHom≡ (funExt (suspension-evaluation n u))
