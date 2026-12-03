{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SphericalInitialLifts where

-- Actual lifts to the first EM Adams stage for the degree-two map and
-- every map from a different positive sphere dimension.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Int.Base using (pos) renaming (_+_ to _+ℤ_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Gr≅πGr; π'∘∙Hom; ∙Π)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as Coeff
import HopfInvariantOne.Geometry.SphereInitialEMStage as Init
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift

module Initial (k : ℕ) where
  N = 2 + k
  X = S₊∙ N
  module I = Init.Initial (suc k)

  module Other (j : ℕ) (distinct : ¬ (N ≡ suc j)) (f : S₊∙ (suc j) →∙ X) where
    module C = Lift.Coordinates I.observations f
    lift : PT.∥ C.LiftData ∥₁
    lift = C.merely-lift λ a → Init.Initial.other-degree j (suc k) distinct (ST.∣ I.observations a ∘∙ f ∣₂)

  twice : X →∙ X
  twice = ∙Π (idfun∙ X) (idfun∙ X)

  integer-degree : Iso.fun (πₙ'Sⁿ≅ℤ (suc k) .fst) ST.∣ twice ∣₂ ≡ pos 2
  integer-degree = IsGroupHom.pres· (πₙ'Sⁿ≅ℤ (suc k) .snd) (ST.∣ idfun∙ X ∣₂) (ST.∣ idfun∙ X ∣₂)
    ∙ cong₂ _+ℤ_ (πₙ'Sⁿ≅ℤ-idfun∙ (suc k)) (πₙ'Sⁿ≅ℤ-idfun∙ (suc k))

  module D = Lift.Coordinates I.observations twice

  private
    K = EM∙ ℤ/2 N
    e = compGroupEquiv (GroupIso→GroupEquiv (π'Gr≅πGr (suc k) K)) (Coeff.Coefficients.EM-homotopy-equivalence ℤ/2 k)
    module G = GroupStr (π'Gr (suc k) K .snd)
    h = π'∘∙Hom (suc k) I.fundamental
    v = h .fst ST.∣ idfun∙ X ∣₂

    double : (x : π'Gr (suc k) K .fst) → G._·_ x x ≡ G.1g
    double x = isoFunInjective (equivToIso (e .fst)) _ _
      (IsGroupHom.pres· (e .snd) x x ∙ add-twice (e .fst .fst x) ∙ sym (IsGroupHom.pres1 (e .snd)))
      where
      open import Cubical.Algebra.AbGroup.Base
      module F = AbGroupStr (ℤ/2 .snd)
      add-twice : (z : ℤ/2 .fst) → F._+_ z z ≡ F.0g
      add-twice = ℤ/2-elim refl refl

  coordinate-zero : ST.∣ I.fundamental ∘∙ twice ∣₂ ≡ 0ₕ∙ N
  coordinate-zero = IsGroupHom.pres· (h .snd) (ST.∣ idfun∙ X ∣₂) (ST.∣ idfun∙ X ∣₂) ∙ double v

  degree-two-lift : PT.∥ D.LiftData ∥₁
  degree-two-lift = D.merely-lift (λ _ → coordinate-zero)
