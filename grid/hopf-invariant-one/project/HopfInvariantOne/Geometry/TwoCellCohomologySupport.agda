{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.TwoCellCohomologySupport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Geometry.CofiberCounit as Cof

module At (a b : ℕ) (f : S₊∙ (suc a) →∙ S₊∙ (suc b)) where
  private module C = Cof.PointedArrow f using (Cofiber; quotient)
  abstract
    vanishes : (d : ℕ) → ¬ (suc d ≡ suc a) → ¬ (2 + d ≡ suc b)
      → (x : coHomRed (2 + d) ℤ/2 C.Cofiber) → x ≡ 0ₕ∙ (2 + d)
    vanishes d top bottom x = PT.rec (ST.squash₂ _ _) (λ { (y , eq) → sym eq
      ∙ cong (L.connecting .fst) (Sphere.Initial.other-degree a d top y) ∙ IsGroupHom.pres1 (L.connecting .snd) })
      (L.kernel-quotient-image-connecting x (Sphere.Initial.other-degree b (suc d) bottom (coHomFun∙ _ C.quotient x)))
      where module L = LES.Sequence f ℤ/2 (suc d)
