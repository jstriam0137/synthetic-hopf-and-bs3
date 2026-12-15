{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MuDetect where

-- The two-primary generator of π₈(S⁵) does not desuspend as a map
-- of Moore spaces. Every possible desuspension of order dividing eight
-- in π₇(S⁴) has order dividing four.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int using (ℤ; pos; isIntegralℤ; injPos)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; idGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·; ℤ·≡·)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.QuaternionicBoundary using (seven-four)
import LowMoore

open IsGroupHom
B = π'Gr 6 (S₊∙ 4)
A = π'Gr 7 (S₊∙ 5)
E = suspMapπ'Hom {A = S₊∙ 4} 6

private
  C = ℤGroup/ 12
  P = DirProd ℤGroup C
  module C = GroupStr (snd C)
  j = GroupEquiv→GroupHom seven-four
  e = fst seven-four

  abstract
    integer : (x : ℤ) → pos 8 ℤ[ ℤGroup ]· x ≡ pos 0 → x ≡ pos 0
    integer x p = isIntegralℤ (pos 8) x (ℤ·≡· (pos 8) x ∙ p)
      (λ r → snotz (injPos r))

    cyclic : (x : fst C) → pos 8 ℤ[ C ]· x ≡ C.1g → pos 4 ℤ[ C ]· x ≡ C.1g
    cyclic x p = sym (C.·IdR _) ∙ cong ((pos 4 ℤ[ C ]· x) C.·_) (sym p)
      ∙ sym (distrℤ· C x (pos 4) (pos 8)) ∙ Chart.period 11 C idGroupEquiv x

    reduce : (x : fst P) → pos 8 ℤ[ P ]· x ≡ GroupStr.1g (snd P)
      → pos 4 ℤ[ P ]· x ≡ GroupStr.1g (snd P)
    reduce (z , a) p = ≡-× (cong (pos 4 ℤ[ ℤGroup ]·_) (integer z (cong fst p))
      ∙ rUnitℤ· ℤGroup (pos 4)) (cyclic a (cong snd p))

abstract
  four : (x : fst B) → pos 8 ℤ[ B ]· x ≡ 1π' 7 → pos 4 ℤ[ B ]· x ≡ 1π' 7
  four x p = sym (retEq e _) ∙ cong (invEq e)
    (homPresℤ· j x (pos 4)
      ∙ reduce (fst j x) (sym (homPresℤ· j x (pos 8)) ∙ cong (fst j) p ∙ pres1 (snd j))
      ∙ sym (pres1 (snd j))) ∙ retEq e _

module M = LowMoore.Space 6 8
module Into = M.Into (S₊∙ 4)

abstract
  no-desuspension : (a : fst A) → ¬ (pos 4 ℤ[ A ]· a ≡ 1π' 8) →
    (x : fst B) → fst E x ≡ a → ¬ Into.Extends x
  no-desuspension a nz x p h = nz (cong (pos 4 ℤ[ A ]·_) (sym p)
    ∙ sym (homPresℤ· E x (pos 4)) ∙ cong (fst E) (four x (Into.obstruction x h))
    ∙ pres1 (snd E))
