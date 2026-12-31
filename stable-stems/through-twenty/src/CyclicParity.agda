{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicParity where

-- Compare two homomorphisms out of the infinite cyclic group at 1
-- to obtain the required inclusion of kernels.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import StemThree.CyclicPower as Power
import IntegralLine
open IsGroupHom

module At {A B C : Group₀} (p : GroupHom A B) (h : GroupHom A C)
    (a : GroupEquiv ℤGroup A) (c : GroupEquiv (ℤGroup/ 2) C)
    (i : fst A) (j : fst C) (w : fst B)
    (s : fst (fst a) (pos 1) ≡ i) (t : fst (fst c) (1 , tt) ≡ j)
    (g : fst p i ≡ w) (u : fst h i ≡ j)
    (period : pos 2 ℤ[ B ]· w ≡ GroupStr.1g (snd B)) where
  private
    l = Power.Generated.hom B w 1 period
    k = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv c)) l
    abstract
      value : fst p (fst (fst a) (pos 1)) ≡ fst k (fst h (fst (fst a) (pos 1)))
      value = cong (fst p) s ∙ g ∙ sym (GroupStr.·IdR (snd B) w) ∙ sym (cong (fst l)
        (retEq (fst c) (1 , tt))) ∙ cong (fst k) (t ∙ sym u ∙ sym (cong (fst h) s))
  abstract
    even : (x : fst A) → isInKer h x → isInKer p x
    even x z = IntegralLine.agree a p (compGroupHom h k) value x ∙ cong (fst k) z ∙ pres1 (snd k)
