{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.EMHomotopyEvaluation where

-- Evaluation of actual reduced cohomology classes on actual abelian
-- homotopy groups.  The coefficient target is computed from the checked
-- mapping-space loop equivalence, with all homotopy degree offsets shown.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using (H⁰[Unit,G]≅G)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
import HopfInvariantOne.Serre.MappingLoops as Mapping

private
  variable
    ℓ : Level

loop-identity : (X : Pointed ℓ) → Ω→ (idfun∙ X) ≡ idfun∙ (Ω X)
loop-identity X = →∙Homogeneous≡ (isHomogeneousPath _ _)
  (funExt λ p → sym (rUnit p))

iterated-loop-identity : (q : ℕ) (X : Pointed ℓ)
  → Ω^→ q (idfun∙ X) ≡ idfun∙ ((Ω^ q) X)
iterated-loop-identity zero X = refl
iterated-loop-identity (suc q) X = cong Ω→ (iterated-loop-identity q X)
  ∙ loop-identity ((Ω^ q) X)

πAbMap-identity : (n : ℕ) (X : Pointed ℓ) → πAbMap n (idfun∙ X) ≡ idGroupHom
πAbMap-identity n X = GroupHom≡ (funExt
  (ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (cong (λ h → h .fst p) (iterated-loop-identity (2 + n) X)))))

module Coefficients (G : AbGroup ℓ) where
  module M = Mapping.Construction Unit G

  unit-evaluation : (d : ℕ) → M.Mapping d ≃∙ EM∙ G d
  unit-evaluation d = isoToEquiv unit-iso , refl
    where
    unit-iso : Iso (Unit → EM G d) (EM G d)
    unit-iso .Iso.fun f = f tt
    unit-iso .Iso.inv x _ = x
    unit-iso .Iso.sec x = refl
    unit-iso .Iso.ret f = funExt λ { tt → refl }

  private
    to-unit-mapping : (n : ℕ) → EM∙ G (2 + n) ≃∙ M.Mapping ((2 + n) + 0)
    to-unit-mapping n = subst (λ d → EM∙ G (2 + n) ≃∙ M.Mapping d)
      (sym (+-zero (2 + n))) (invEquiv∙ (unit-evaluation (2 + n)))

  EM-homotopy-equivalence : (n : ℕ) → AbGroupEquiv (πAb n (EM∙ G (2 + n))) G
  EM-homotopy-equivalence n = compGroupEquiv
    (πIso (to-unit-mapping n) (suc n))
    (compGroupEquiv (M.homotopy-cohomology-group-equivalence (suc n) 0) H⁰[Unit,G]≅G)

  coefficient-hom : (n : ℕ) → AbGroupHom (πAb n (EM∙ G (2 + n))) G
  coefficient-hom n = GroupEquiv→GroupHom (EM-homotopy-equivalence n)

module Evaluation (G : AbGroup ℓ) (n : ℕ) where
  open Coefficients G

  evaluate : {X : Pointed ℓ} → coHomRed (2 + n) G X → AbGroupHom (πAb n X) G
  evaluate = ST.rec isSetGroupHom
    (λ u → compGroupHom (πAbMap n u) (coefficient-hom n))

  evaluate-representative : {X : Pointed ℓ} (u : X →∙ EM∙ G (2 + n))
    → evaluate ST.∣ u ∣₂ ≡ compGroupHom (πAbMap n u) (coefficient-hom n)
  evaluate-representative u = refl

  evaluate-natural : {X Y : Pointed ℓ} (f : X →∙ Y) (u : coHomRed (2 + n) G Y)
    → evaluate (coHomFun∙ (2 + n) f u)
      ≡ compGroupHom (πAbMap n f) (evaluate u)
  evaluate-natural f = ST.elim (λ _ → isProp→isSet (isSetGroupHom _ _))
    (λ u → GroupHom≡ (funExt λ x →
      cong (coefficient-hom n .fst) (πAbMap-compose-point n u f x)))

  universal-class : coHomRed (2 + n) G (EM∙ G (2 + n))
  universal-class = ST.∣ idfun∙ (EM∙ G (2 + n)) ∣₂

  universal-evaluation : evaluate universal-class ≡ coefficient-hom n
  universal-evaluation = GroupHom≡ (funExt λ x →
    cong (coefficient-hom n .fst) (cong (λ h → h .fst x) (πAbMap-identity n (EM∙ G (2 + n)))))

  coordinate-evaluation : {X : Pointed ℓ} (coordinate : X →∙ EM∙ G (2 + n))
    → evaluate (coHomFun∙ (2 + n) coordinate universal-class)
      ≡ compGroupHom (πAbMap n coordinate) (coefficient-hom n)
  coordinate-evaluation coordinate = evaluate-natural coordinate universal-class
    ∙ cong (compGroupHom (πAbMap n coordinate)) universal-evaluation
