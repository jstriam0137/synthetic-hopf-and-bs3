{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenOctonionCoordinates where

-- The two octonion summands behave differently under E₈. The
-- Whitehead image lies entirely in E₇B₇, and on an element Eg
-- it is precisely the suspension of δg.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_∘∙_)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StableStems.Range using (module Stem)
open import BS3OctonionicProjection using (projection)
open import ThreeByThree using (send)
open import FifteenSevenLower using (A; e; B₇; two; back)
open import EightLetterBoundary using (P; kernel) renaming (A to B₈; E to E₈)
import OctonionicSquare as O
import OctonionicSplitting as Oct
import StemSeven.Signs as Signs
import NineKernel
open IsGroupHom

E₇ = suspMapπ'Hom {A = S₊∙ 7} 21
put = π'∘∙Hom 22 projection
trace : GroupHom B₈ A
trace = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv e))
  (fst , makeIsGroupHom (λ _ _ → refl))
D = compGroupHom P back
put₉ = compGroupHom put E₈
double = compGroupHom E₇ E₈
module X = GroupStr (snd A)
module Y = GroupStr (snd B₇)
module Z = GroupStr (snd B₈)

abstract
  head : (a : fst A) → fst (fst e) (a , Y.1g) ≡ fst put a
  head a = Oct.formula 21 a Y.1g ∙ cong (fst put a Z.·_) (pres1 (snd E₇)) ∙ Z.·IdR _

  tail : (b : fst B₇) → fst (fst e) (X.1g , b) ≡ fst E₇ b
  tail b = Oct.formula 21 X.1g b ∙ cong (Z._· fst E₇ b) (pres1 (snd put)) ∙ Z.·IdL _

  forget : (b : fst B₇) → isInKer trace (fst E₇ b)
  forget b = cong (fst trace) (sym (tail b)) ∙ cong fst (retEq (fst e) (X.1g , b))

  section : (a : fst A) → fst trace (fst put a) ≡ a
  section a = cong (fst trace) (sym (head a)) ∙ cong fst (retEq (fst e) (a , Y.1g))

  recover : (b : fst B₇) → fst back (fst E₇ b) ≡ b
  recover b = cong (fst back) (sym (tail b)) ∙ cong snd (retEq (fst e) (X.1g , b))

  decompose : (x : fst B₈) → x ≡ fst put (fst trace x) Z.· fst E₇ (fst back x)
  decompose x = sym (secEq (fst e) x) ∙ Oct.formula 21 _ _

private
  module Axis = Signs.At B₈
  module From (g : Stem.Representative 8 4) where
    module C = O.On 21 g
    private
      a = C.top
      b = C.bottom
      abstract
        self : Z.inv C.square ≡ C.square
        self = sym (GroupTheory.invUniqueL B₈ {g = C.square} {h = C.square}
          (sym (Axis.double C.square) ∙ send {n = 2} P a (two a)))

        ignore : {x : fst B₈} → Axis.Signed x C.square → x ≡ C.square
        ignore (inl p) = p
        ignore (inr p) = p ∙ self

    abstract
      value : fst E₇ b ≡ fst P a
      value = sym (GroupTheory.invInv B₈ (fst E₇ b)) ∙ cong Z.inv
        (sym (presinv (snd E₇) b) ∙ sym (tail (Y.inv b))
          ∙ cong (λ z → fst (fst e) (z , Y.inv b)) (sym (two a))
          ∙ ignore C.coordinates) ∙ self

abstract
  read : (g : Stem.Representative 8 4) → fst D (O.On.top 21 g) ≡ O.On.bottom 21 g
  read g = cong (fst back) (sym (From.value g)) ∙ recover _

  value : (a : fst A) → fst E₇ (fst D a) ≡ fst P a
  value a = subst (λ u → fst E₇ (fst D u) ≡ fst P u) (secEq (fst (Stem.step 8 4)) a)
    (S.elim {B = λ x → let z = fst (fst (Stem.step 8 4)) x in fst E₇ (fst D z) ≡ fst P z}
      (λ _ → S.isSetPathImplicit) (λ g → cong (fst E₇) (read g) ∙ From.value g)
      (invEq (fst (Stem.step 8 4)) a))

  invisible : (x : fst B₈) → isInKer E₈ x → isInKer trace x
  invisible x p = T.rec (X.is-set _ _) (λ { (v , t) →
    cong (fst trace) (sym (value v ∙ t)) ∙ forget _ }) (kernel x p)

  mono : isInjective put₉
  mono a p = sym (section a) ∙ invisible (fst put a) p

  killed : (a : fst A) → isInKer double (fst D a)
  killed a = cong (fst E₈) (value a) ∙ NineKernel.James.Degree.killed 6 21 a

  exact : (x : fst B₇) → isInKer double x → isInIm D x
  exact x p = T.map (λ { (v , t) → v , cong (fst back) t ∙ recover x }) (kernel (fst E₇ x) p)
