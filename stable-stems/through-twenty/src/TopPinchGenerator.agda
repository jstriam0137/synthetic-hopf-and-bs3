{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TopPinchGenerator where

-- The top class of a mapping cone is forced by the pinch map if
-- the target has no cohomology in that degree. In particular there
-- need be no gap between the top two cells.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout as P
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
import HopfInvariantOne.Geometry.CofiberCohomologyPuppe as Puppe
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
open import StemSeven.CellCollapse using (collapse)

open import SeparatedCells using (H; sphere-generator)

module At (a : ℕ) {B : Pointed₀} (f : S₊∙ (2 + a) →∙ B)
  (gap : (x : H (3 + a) B) → x ≡ 0ₕ∙ (3 + a)) where
  open PointedArrow f using (Cofiber; quotient)
  pinch : Cofiber →∙ S₊∙ (3 + a)
  pinch = collapse , refl

  private
    module U = Puppe.CofiberTerm f ℤ/2 (3 + a)
    abstract
      comparison : connecting∙ (fst f) ≡ pinch
      comparison i = funExt pointwise i , refl
        where
        pointwise : (x : typ Cofiber) → fst (connecting∙ (fst f)) x ≡ fst pinch x
        pointwise (P.inl tt) = refl
        pointwise (P.inr _) = refl
        pointwise (P.push _ j) = refl

  abstract
    generator : (x : H (3 + a) Cofiber) → ¬ (x ≡ 0ₕ∙ (3 + a)) →
      x ≡ coHomFun∙ (3 + a) pinch ST.∣ Sphere.Initial.fundamental (2 + a) ∣₂
    generator x nz = PT.rec (ST.squash₂ _ _) (λ { (y , p) → sym p
      ∙ cong (fst U.connecting-pullback) (sphere-generator (suc a) y (λ e →
        nz (sym p ∙ cong (fst U.connecting-pullback) e ∙ IsGroupHom.pres1 (snd U.connecting-pullback))))
      ∙ cong (λ z → coHomFun∙ (3 + a) z ST.∣ Sphere.Initial.fundamental (2 + a) ∣₂) comparison })
      (U.kernel-quotient-image-connecting x (gap _))
