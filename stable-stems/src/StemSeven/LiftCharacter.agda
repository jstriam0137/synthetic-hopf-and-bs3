{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LiftCharacter where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq; isEquiv)
open import Cubical.Data.Nat.Order using (<→≢)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Gr≅πGr)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
import HopfInvariantOne.Geometry.FiniteEMOffDegreeLift as Off
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SphereFundamentalCross as Sphere
import HopfInvariantOne.Geometry.SphericalCoefficientEvaluation as Read
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Evaluation
import StemThree.OffDegreeProjection as Injective
import StemSeven.SquareObservations as First
import StemSeven.NinthRelation as W

private
  module FirstIso where
    -- The first fibre projection is an equivalence on π₁₆, so evaluation
    -- of a realized Sq⁸ coordinate gives a character of the actual group.

    module I = First.I
    module Core where
      module R = Reps.At {ℓ-zero} 14 using (cl; natural)
      module E = Evaluation.Evaluation ℤ/2 14 using (evaluate)
      T = AbGroup→Group (πAb 14 I.S.next)
      B = AbGroup→Group (πAb 14 (S₊∙ 9))
      G = π'Gr 15 (S₊∙ 9)

      p : GroupHom T B
      p = πAbMap 14 I.S.projection

      bij : BijectionIso T B
      BijectionIso.fun bij = p
      BijectionIso.inj bij = Injective.At.injective I.observations 14 (λ _ → <→≢ (7 , refl))
      BijectionIso.surj bij = Off.At.lift I.observations 14 (λ _ → <→≢ (6 , refl))

      module Raise (A X Y : Group₀) (b : BijectionIso X Y) (v : GroupHom A Y) where
        private
          e = BijectionIsoToGroupEquiv b
        abstract
          hom : GroupHom A X
          hom = compGroupHom v (GroupEquiv→GroupHom (invGroupEquiv e))
          beta : (a : fst A) (x : fst X) → fst (BijectionIso.fun b) x ≡ fst v a
            → fst hom a ≡ x
          beta a x q = cong (invEq (fst e)) (sym q) ∙ retEq (fst e) x

      module U = Raise G T B bij (GroupIso→GroupHom {G = G} {H = B} (π'Gr≅πGr 15 (S₊∙ 9)))
      open U using () renaming (hom to up)

      abstract
        lifted : (f : S₊∙ 16 →∙ S₊∙ 9) (y : S₊∙ 16 →∙ I.S.next)
          → I.S.projection ∘∙ y ≡ f
          → fst up ST.∣ f ∣₂ ≡ R.cl {X = I.S.next} y
        lifted f y q = U.beta ST.∣ f ∣₂ (R.cl {X = I.S.next} y)
          (R.natural {X = I.S.next} {Y = S₊∙ 9} I.S.projection y ∙ cong (R.cl {X = S₊∙ 9}) q)

-- The first fibre projection is an equivalence on π₁₆, so evaluation
-- of a realized Sq⁸ coordinate gives a character of the actual group.

open FirstIso using (module I; module Core)
open Core using (module R; module E; T; G; lifted)
open Core.U using () renaming (hom to up)

private
  module Scalar (d : coHomRed 16 ℤ/2 I.S.next) where
    coordinate : GroupHom T (ℤGroup/ 2)
    coordinate = E.evaluate {X = I.S.next} d

    abstract
      read : GroupHom G (ℤGroup/ 2)
      read = compGroupHom {F = G} {G = T} {H = ℤGroup/ 2} up coordinate

      on-lift : (f : S₊∙ 16 →∙ S₊∙ 9) (y : S₊∙ 16 →∙ I.S.next)
        → I.S.projection ∘∙ y ≡ f
        → fst read ST.∣ f ∣₂ ≡ Sphere.Top.read 16 (coHomFun∙ 16 y d)
      on-lift f y q = cong (fst coordinate) (lifted f y q)
        ∙ Read.At.evaluate 14 {A = I.S.next} y d

module At (r : First.Stage.R.RealizationData) where
  e8 : coHomRed 16 ℤ/2 I.S.next
  e8 = ST.∣ r .fst W.i₈ ∣₂
  open Scalar e8 public using (read; on-lift)
