{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SyntheticGeometry.BS3.LowerGeometry.RelativeClassSection where

-- An actual nullhomotopy of the restricted degree-two class gives a
-- multiplicative lift into its actual homotopy-fiber extension.  The
-- normalization at the base point and the entire loop readback are kept.
open import Cubical.Foundations.Prelude hiding (lift; Lift)
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed.Base
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Loopspace using (Ω→; Ω→pres∙)
import Cubical.HITs.EilenbergMacLane1 as EM
import Cubical.Homotopy.EilenbergMacLane.Properties as EMP
open import SyntheticGeometry.Cellular.LowerOrbit.RealizeLoopTransfer using (loop-group)
import SyntheticGeometry.BS3.LowerGeometry.ClassExtension as Class

private
  variable
    ℓG ℓH ℓZ : Level

nullity : {G : Group ℓG} {H : Group ℓH} {Z : Type ℓZ}
  → (j : GroupHom G H) → (EM.EM₁ H → Z) → Type (ℓ-max ℓG ℓZ)
nullity {G = G} j f = (x : EM.EM₁ G) → f EM.embase ≡ f (EMP.inducedFun-EM₁ j x)

zero : {G : Group ℓG} {Z : Type ℓZ} → (EM.EM₁ G → Z) → Type (ℓ-max ℓG ℓZ)
zero {G = G} f = (x : EM.EM₁ G) → f EM.embase ≡ f x

module Lift {G : Group ℓG} {H : Group ℓH} (j : GroupHom G H)
  {Z : Type ℓZ} (level-Z : isOfHLevel 4 Z) (f : EM.EM₁ H → Z)
  (null : nullity j f) where
  private
    induced : EM.EM₁ G → EM.EM₁ H
    induced = EMP.inducedFun-EM₁ j
    module E = Class.Extension H Z level-Z f using
      (Total; total-groupoid; project; projects; classifying-loops; module K)

  section-map : EM.EM₁ G → E.K.E
  section-map x = induced x , sym (null EM.embase) ∙ null x

  at-base : section-map EM.embase ≡ E.K.point
  at-base = ΣPathP (refl , lCancel (null EM.embase))

  pointed : (EM.EM₁ G , EM.embase) →∙ (E.K.E , E.K.point)
  pointed = section-map , at-base

  lift : GroupHom G E.Total
  lift = compGroupHom {G = loop-group (EM.EM₁ G , EM.embase) EM.emsquash}
    (EM.emloop , makeIsGroupHom (EM.emloop-comp G))
    (Ω→ pointed .fst , makeIsGroupHom (Ω→pres∙ pointed))

  loop-readback : (g : G .fst) → cong fst (lift .fst g) ≡ EM.emloop (j .fst g)
  loop-readback g =
    cong-∙∙ fst (sym at-base) (cong section-map (EM.emloop g)) at-base
      ∙ sym (rUnit (EM.emloop (j .fst g)))

  projects : (g : G .fst) → E.project .fst (lift .fst g) ≡ j .fst g
  projects g = invEq (congEquiv (isoToEquiv (E.classifying-loops .fst)))
    (E.projects (lift .fst g) ∙ loop-readback g)

module Absolute (G : Group ℓG) (Z : Type ℓZ)
  (level-Z : isOfHLevel 4 Z) (f : EM.EM₁ G → Z) (null : zero f) where
  private
    module E = Class.Extension G Z level-Z f using (Total; project)
    module L = Lift idGroupHom level-Z f
      (λ x → null (EMP.inducedFun-EM₁ idGroupHom x)) using (lift; projects)
  split : Σ[ h ∈ GroupHom G E.Total ] ((g : G .fst) → E.project .fst (h .fst g) ≡ g)
  split = L.lift , L.projects
