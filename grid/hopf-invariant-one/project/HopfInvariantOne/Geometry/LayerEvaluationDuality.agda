{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.LayerEvaluationDuality where

-- The first relative differential is dual, under actual cofiber
-- evaluation, to the actual cohomology layer differential.  This uses
-- the previously proved cone/connecting square and actual suspension
-- evaluation; there is no algebraic differential in the hypotheses.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.Susp.Properties using (toSuspPointed)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import HopfInvariantOne.Geometry.HomotopyLES
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point)
open import HopfInvariantOne.Geometry.RelativeLoopShift using (homotopy-loop-shift-one)
open import HopfInvariantOne.Geometry.LoopShiftNaturality
open import HopfInvariantOne.Geometry.SuspensionNormalization using (standard-suspension)
open import HopfInvariantOne.Geometry.SuspensionEvaluation using (homotopy-suspension; suspension-evaluation)
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Eval
import HopfInvariantOne.Geometry.CofiberCogapConnectivity as CG
import HopfInvariantOne.Geometry.LayerDifferentialCompatibility as Geometry
import HopfInvariantOne.Geometry.CohomologyLayerComplex as LC

module E (n : ℕ) = Eval.Evaluation ℤ/2 n

relative-to-cofiber : {A B : Pointed₀} (n : ℕ) (f : A →∙ B)
  → AbGroupHom (πAb n (fiber∙ f)) (πAb (suc n) (PointedArrow.Cofiber f))
relative-to-cofiber n f = compGroupHom (πAbMap n (CG.Cogap.relative-loop f))
  (GroupEquiv→GroupHom (homotopy-loop-shift-one n (PointedArrow.Cofiber f)))

relative-evaluation : {A B : Pointed₀} (n : ℕ) (f : A →∙ B)
  → coHomRed (3 + n) ℤ/2 (PointedArrow.Cofiber f) → AbGroupHom (πAb n (fiber∙ f)) ℤ/2
relative-evaluation n f u = compGroupHom (relative-to-cofiber n f) (E.evaluate (suc n) u)

private
  double-shift : (n : ℕ) (X : Pointed₀)
    → AbGroupHom (πAb n (Ω (Ω X))) (πAb (2 + n) X)
  double-shift n X = compGroupHom (GroupEquiv→GroupHom (homotopy-loop-shift-one n (Ω X)))
    (GroupEquiv→GroupHom (homotopy-loop-shift-one (suc n) X))

module Duality {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C) where
  module F = PointedArrow f
  module G = PointedArrow g
  module Fr = CG.Cogap f
  module Gr = CG.Cogap g
  module D = Geometry.Differential f g
  module H (d : ℕ) = LC.Differential f g ℤ/2 d

  relative-first-differential : (n : ℕ)
    → AbGroupHom (πAb (suc n) (fiber∙ g)) (πAb n (fiber∙ f))
  relative-first-differential n = compGroupHom
    (GroupEquiv→GroupHom (invGroupEquiv (homotopy-loop-shift-one n (fiber∙ g))))
    (πAbMap n D.relative-differential)

  private
    comparison-on-loop : (n : ℕ) (y : πAb n (Ω (fiber∙ g)) .fst)
      → πAbMap (2 + n) D.layer-differential .fst
          (relative-to-cofiber (suc n) g .fst (homotopy-loop-shift-one n (fiber∙ g) .fst .fst y))
        ≡ homotopy-suspension (suc n) F.Cofiber .fst
          (relative-to-cofiber n f .fst (πAbMap n D.relative-differential .fst y))
    comparison-on-loop n y =
      cong (λ z → πAbMap (2 + n) D.layer-differential .fst
        (homotopy-loop-shift-one (suc n) G.Cofiber .fst .fst z))
        (sym (loop-shift-natural-point n Gr.relative-loop y))
      ∙ sym (loop-shift-natural-point (suc n) D.layer-differential
        (homotopy-loop-shift-one n (Ω G.Cofiber) .fst .fst (πAbMap n (Ω→ Gr.relative-loop) .fst y)))
      ∙ cong (homotopy-loop-shift-one (suc n) (Susp∙ (typ F.Cofiber)) .fst .fst)
        (sym (loop-shift-natural-point n (Ω→ D.layer-differential)
          (πAbMap n (Ω→ Gr.relative-loop) .fst y)))
      ∙ cong (double-shift n (Susp∙ (typ F.Cofiber)) .fst)
        (cong (λ h → h .fst y) (D.differential-homotopy-comparison n))
      ∙ cong (λ z → double-shift n (Susp∙ (typ F.Cofiber)) .fst
        (πAbMap n (Ω→ (toSuspPointed F.Cofiber)) .fst z))
        (πAbMap-compose-point n Fr.relative-loop D.relative-differential y)
      ∙ cong (homotopy-loop-shift-one (suc n) (Susp∙ (typ F.Cofiber)) .fst .fst)
        (loop-shift-natural-point n (toSuspPointed F.Cofiber)
          (πAbMap n Fr.relative-loop .fst (πAbMap n D.relative-differential .fst y)))

  layer-relative-comparison : (n : ℕ) (x : πAb (suc n) (fiber∙ g) .fst)
    → πAbMap (2 + n) D.layer-differential .fst (relative-to-cofiber (suc n) g .fst x)
      ≡ homotopy-suspension (suc n) F.Cofiber .fst
        (relative-to-cofiber n f .fst (relative-first-differential n .fst x))
  layer-relative-comparison n x =
    cong (λ z → πAbMap (2 + n) D.layer-differential .fst (relative-to-cofiber (suc n) g .fst z))
      (sym (secEq (homotopy-loop-shift-one n (fiber∙ g) .fst) x))
    ∙ comparison-on-loop n (invEq (homotopy-loop-shift-one n (fiber∙ g) .fst) x)

  differential-evaluation-duality : (n : ℕ)
    (u : coHomRed (3 + n) ℤ/2 F.Cofiber) (x : πAb (suc n) (fiber∙ g) .fst)
    → relative-evaluation (suc n) g (H.differential (3 + n) .fst u) .fst x
      ≡ relative-evaluation n f u .fst (relative-first-differential n .fst x)
  differential-evaluation-duality n u x =
    cong (λ v → E.evaluate (2 + n) v .fst (relative-to-cofiber (suc n) g .fst x))
      (cong (λ h → h .fst u) (H.differential-is-layer-pullback (3 + n)))
    ∙ cong (λ h → h .fst (relative-to-cofiber (suc n) g .fst x))
      (E.evaluate-natural (2 + n) D.layer-differential (standard-suspension (3 + n) .fst u))
    ∙ cong (E.evaluate (2 + n) (standard-suspension (3 + n) .fst u) .fst)
      (layer-relative-comparison n x)
    ∙ suspension-evaluation (suc n) u (relative-to-cofiber n f .fst (relative-first-differential n .fst x))

  differential-evaluation-duality-hom : (n : ℕ) (u : coHomRed (3 + n) ℤ/2 F.Cofiber)
    → relative-evaluation (suc n) g (H.differential (3 + n) .fst u)
      ≡ compGroupHom (relative-first-differential n) (relative-evaluation n f u)
  differential-evaluation-duality-hom n u = GroupHom≡ (funExt (differential-evaluation-duality n u))
