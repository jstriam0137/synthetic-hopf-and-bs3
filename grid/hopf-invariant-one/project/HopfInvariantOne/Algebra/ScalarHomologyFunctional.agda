{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.ScalarHomologyFunctional where

-- Descend a concrete linear F₂-valued functional which vanishes on
-- incoming boundaries to a concrete additive functional on homology.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; _⊕_)
open import Cubical.Data.Bool.Properties using (isSetBool; false≢true)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Comparison.Homology as HC

private
  equal-bits : (a b : Bool) → a ⊕ b ≡ false → a ≡ b
  equal-bits false false p = refl
  equal-bits false true p = Empty.rec (false≢true (sym p))
  equal-bits true false p = Empty.rec (false≢true (sym p))
  equal-bits true true p = refl

module Construction (C : HC.ShortComplex ℓ-zero) (f : AbGroupHom (HC.ShortComplex.Middle C) AC.Scalars)
  (vanishes : (a : HC.ShortComplex.Incoming C .fst) → f .fst (HC.ShortComplex.incoming C .fst a) ≡ false) where
  private
    module H = HC.Construction C
    eval : H.Cycles .fst → Bool
    eval x = f .fst (x .fst)
    difference : (x y : H.Cycles .fst) → eval (H.Zg._-_ x y) ≡ eval x ⊕ eval y
    difference x y = IsGroupHom.pres· (f .snd) (x .fst) (AbGroupStr.-_ (HC.ShortComplex.Middle C .snd) (y .fst))
      ∙ cong (eval x ⊕_) (IsGroupHom.presinv (f .snd) (y .fst))
    respects : (x y : H.Cycles .fst) → H.Relation x y → eval x ≡ eval y
    respects x y = PT.rec (isSetBool _ _) λ { (a , boundary) → equal-bits (eval x) (eval y)
      (sym (difference x y) ∙ cong eval (sym boundary) ∙ vanishes a) }
  quotient : AbGroupHom H.Homology AC.Scalars
  quotient .fst = SQ.rec isSetBool eval respects
  quotient .snd = makeIsGroupHom (SQ.elimProp2 (λ x y → isSetBool _ _) (λ x y → IsGroupHom.pres· (f .snd) (x .fst) (y .fst)))
  on-class : (z : H.Cycles .fst) → quotient .fst (H.class z) ≡ f .fst (z .fst)
  on-class z = refl
