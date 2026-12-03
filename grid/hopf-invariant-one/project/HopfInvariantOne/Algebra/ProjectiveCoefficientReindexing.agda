{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Algebra.ProjectiveCoefficientReindexing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Bool using (Bool; true; false; false≢true; isSetBool)
open import Cubical.Relation.Nullary using (yes; no; ¬_; Dec)
import Cubical.Data.Empty as Empty
import Cubical.Data.Vec as V
import Cubical.Data.Vec.OperationsNat as Vec
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; makeIsGroupHom)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
import HopfInvariantOne.Algebra.DirectSumSelection as Sum
import HopfInvariantOne.Algebra.ProjectiveChronologicalPaths as C
import HopfInvariantOne.Algebra.ProjectiveCartanMaskParity as Gate
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.WordVariableBlockSeparation as Sep

private
  diagonal : ∀ {p} (w : Vars.Grade p) → C.Boolean.charges w w ≡ true
  diagonal V.[] = refl
  diagonal (a V.∷ w) = Gate.on a a _ refl ∙ diagonal w
  sound : ∀ {p} (w v : Vars.Grade p) → C.Boolean.charges w v ≡ true → w ≡ v
  sound V.[] V.[] eq = refl
  sound (a V.∷ w) (b V.∷ v) eq with discreteℕ b a
  ... | no ne = Empty.rec (false≢true eq)
  ... | yes e = cong₂ V._∷_ (sym e) (sound w v eq)
  absent : ∀ {p} (w v : Vars.Grade p) → ¬ (w ≡ v) → C.Boolean.charges w v ≡ false
  absent w v ne = decide (C.Boolean.charges w v) refl
    where
    decide : (b : Bool) → C.Boolean.charges w v ≡ b → C.Boolean.charges w v ≡ false
    decide false eq = eq
    decide true eq = Empty.rec (ne (sound w v eq))
  axis : ∀ p (w v : Vars.Grade p) → Vars.At.coeff p w .fst (Vars.monomial v) ≡ C.Boolean.charges w v
  axis p w v with C.Boolean.charges w v
  ... | true = refl
  ... | false = refl

module At {p q : ℕ} (f : Vars.Grade p → Vars.Grade q)
  (unit : f (V.replicate 0) ≡ V.replicate 0)
  (plus : ∀ x y → f (x Vec.+n-vec y) ≡ f x Vec.+n-vec f y)
  (injective : ∀ x y → f x ≡ f y → x ≡ y) where
  module Ring = Sep.GradeMap f unit plus
  private
    module P = Sum.Construction (Vars.Grade p) (λ _ → Scalars)
    charges : ∀ v w → C.Boolean.charges (f v) (f w) ≡ C.Boolean.charges v w
    charges v w with V.VecPath.discreteA→discreteVecA discreteℕ p v w
    ... | yes e = cong (C.Boolean.charges (f v)) (cong f (sym e)) ∙ diagonal (f v) ∙ sym (cong (C.Boolean.charges v) (sym e) ∙ diagonal v)
    ... | no ne = absent (f v) (f w) (λ e → ne (injective v w e)) ∙ sym (absent v w ne)
  coefficient : ∀ v x → Vars.At.coeff q (f v) .fst (Ring.hom .fst x) ≡ Vars.At.coeff p v .fst x
  coefficient v = P.hom-agreement Scalars left right agree
    where
    right = Vars.At.coeff p v
    change : AbGroupHom (CommRing→AbGroup (Vars.R p)) (CommRing→AbGroup (Vars.R q))
    change = Ring.hom .fst , makeIsGroupHom (IsCommRingHom.pres+ (Ring.hom .snd))
    left = compGroupHom change (Vars.At.coeff q (f v))
    agree : ∀ w b → left .fst (P.basis w .fst b) ≡ right .fst (P.basis w .fst b)
    agree w true = axis q (f v) (f w) ∙ charges v w ∙ sym (axis p v w)
    agree w false = IsGroupHom.pres1 (compGroupHom (P.basis w) left .snd) ∙ sym (IsGroupHom.pres1 (compGroupHom (P.basis w) right .snd))
