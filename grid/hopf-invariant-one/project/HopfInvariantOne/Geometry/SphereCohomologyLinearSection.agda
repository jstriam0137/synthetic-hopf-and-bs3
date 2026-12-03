{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphereCohomologyLinearSection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.Data.Nat using (ℕ; suc; discreteℕ)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sum using (inr)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom; invGroupEquiv; compGroupEquiv; compGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHom≅coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sᵐ,G]Full)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Algebra.HomologyFromSingleCoordinate using (binary)
import HopfInvariantOne.Algebra.BooleanCharacterLiftStep as Bit
import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere

module At (n d : ℕ) (A : AbGroup ℓ-zero) (two : Bit.Line.Two A) where
  H = coHomRedGr (suc d) ℤ/2 (S₊∙ (suc n))
  module From (f : AbGroupHom A H) (onto : isSurjective f) where
    Section = Σ[ s ∈ AbGroupHom H A ] ((x : H .fst) → f .fst (s .fst x) ≡ x)
    private
      make : (read : AbGroupEquiv H Scalars) → PT.∥ Section ∥₁
      make read = PT.map (λ { (a , hit) → build a hit }) (onto (invEq (read .fst) true))
        where
        build : (a : A .fst) → f .fst a ≡ invEq (read .fst) true → Section
        build a hit = compGroupHom (read .fst .fst , read .snd) (Bit.Line.hom A two a) ,
          (λ x → eq (read .fst .fst x) ∙ retEq (read .fst) x)
          where
          eq : (b : Bool) → f .fst (Bit.Line.at A a b) ≡ invEq (read .fst) b
          eq false = IsGroupHom.pres1 (f .snd) ∙ sym (IsGroupHom.pres1 (invGroupEquiv read .snd))
          eq true = hit
    choose : PT.∥ Section ∥₁
    choose with discreteℕ (suc d) (suc n)
    ... | yes p = make (compGroupEquiv (invGroupEquiv (coHom≅coHomRed d ℤ/2 (S₊∙ (suc n))))
      (compGroupEquiv (Hⁿ[Sᵐ,G]Full ℤ/2 (suc d) n .fst (inr p)) binary))
    ... | no ne = PT.∣ trivGroupHom , (λ x → IsGroupHom.pres1 (f .snd) ∙ sym (Sphere.Initial.other-degree n d ne x)) ∣₁
