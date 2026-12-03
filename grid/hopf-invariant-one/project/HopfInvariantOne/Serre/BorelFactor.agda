{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelFactor where

-- The basis element (a,false) is Y^a; (a,true) is X Y^a. The
-- single transgression d(X Y^a)=Y^(a+1) and its explicit contraction
-- are actual maps on the direct-sum HIT, not formal symbols.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import HopfInvariantOne.Algebra.DirectSumSelection as Sum
import HopfInvariantOne.Algebra.ExteriorOneResolution as One
import HopfInvariantOne.Algebra.TensorContraction as TC
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

module M = One.Total using (Group; basis; double-zero; augmentation; unit; projection)
module C = One.Coefficients using (A; Scalars)
private
  module S = Sum.Construction ℕ (λ _ → C.A) using (hom-agreement)
  module A = AbGroupStr (M.Group .snd)

d h : AbGroupHom M.Group M.Group
d = One.Total.homotopy
h = One.Total.differential
monomial : ℕ → Bool → Bool → M.Group .fst
monomial a false b = M.basis a .fst (b , false)
monomial a true b = M.basis a .fst (false , b)

abstract
  d-polynomial : ∀ a b → d .fst (monomial a false b) ≡ A.0g
  d-polynomial a b = DS.base-neutral (suc a)
  d-exterior : ∀ a b → d .fst (monomial a true b) ≡ monomial (suc a) false b
  d-exterior a b = refl
  h-constant : ∀ b → h .fst (monomial 0 false b) ≡ A.0g
  h-constant b = refl
  h-polynomial : ∀ a b → h .fst (monomial (suc a) false b) ≡ monomial a true b
  h-polynomial a b = refl
  h-exterior : ∀ a b → h .fst (monomial a true b) ≡ A.0g
  h-exterior zero b = refl
  h-exterior (suc a) b = DS.base-neutral a

  squared : ∀ x → d .fst (d .fst x) ≡ A.0g
  squared = S.hom-agreement M.Group (compGroupHom d d) trivGroupHom (λ a x → DS.base-neutral (2 + a))
  d-projection : ∀ x → d .fst (M.projection .fst x) ≡ A.0g
  d-projection = S.hom-agreement M.Group (compGroupHom M.projection d) trivGroupHom
    (λ { zero x → DS.base-neutral 1 ; (suc a) x → IsGroupHom.pres1 (d .snd) })
  projection-d : ∀ x → M.projection .fst (d .fst x) ≡ A.0g
  projection-d = S.hom-agreement M.Group (compGroupHom d M.projection) trivGroupHom (λ a x → refl)
  contraction : ∀ x → A._+_ (d .fst (h .fst x)) (h .fst (d .fst x)) ≡ A._+_ x (M.projection .fst x)
  contraction x = A.+Comm _ _ ∙ One.Total.contraction x

contracted : TC.Contracted M.Group
contracted .TC.Contracted.differential = d
contracted .TC.Contracted.homotopy = h
contracted .TC.Contracted.projection = M.projection
contracted .TC.Contracted.double-zero = M.double-zero
contracted .TC.Contracted.differential-squared = squared
contracted .TC.Contracted.differential-projection = d-projection
contracted .TC.Contracted.projection-differential = projection-d
contracted .TC.Contracted.projection-squared = One.Total.projection-squared
contracted .TC.Contracted.contraction = contraction

augmented : AC.Augmented M.Group
augmented .AC.Augmented.complex = contracted
augmented .AC.Augmented.augmentation = M.augmentation
augmented .AC.Augmented.unit = M.unit
augmented .AC.Augmented.augmentation-unit = One.Total.augmentation-unit
augmented .AC.Augmented.projection-is-augmentation = One.Total.projection-is-augmentation

cycle-primitive = AC.Exactness.cycle-primitive M.Group augmented
