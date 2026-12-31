{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicImageExponent where

-- A homomorphism out of a cyclic group has image killed by m
-- as soon as the residue m maps to zero.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; suc; ·-identityʳ)
open import Cubical.Data.Int using (ℤ; pos; pos·pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)

module At {A B : Group₀} (c : Comm A) (k : ℕ) (e : GroupEquiv (ℤGroup/ suc k) A)
  (f : GroupHom A B) (m : ℕ) where
  private
    module K = Chart k A e
    module Y = GroupStr (snd B)
    q : GroupHom ℤGroup A
    q = compGroupHom (ℤ→Fin k , isHomℤ→Fin k) (GroupEquiv→GroupHom e)
    h = compGroupHom (Torsion.scale A c m) f

    abstract
      formula : pos m ℤ[ A ]· K.generator ≡ fst q (pos m)
      formula = sym (homPresℤ· q (pos 1) (pos m))
        ∙ cong (fst q) (sym (ℤ·≡· (pos m) (pos 1)) ∙ sym (pos·pos m 1)
          ∙ cong pos (·-identityʳ m))

  abstract
    bound : isInKer f (fst (fst e) (ℤ→Fin k (pos m))) →
      (x : fst A) → pos m ℤ[ B ]· fst f x ≡ Y.1g
    bound p x = sym (homPresℤ· f x (pos m))
      ∙ cong (fst h) (sym (K.generates x)) ∙ homPresℤ· h K.generator n
      ∙ cong (n ℤ[ B ]·_) (cong (fst f) formula ∙ p) ∙ rUnitℤ· B n
      where
      n : ℤ
      n = pos (fst (invEq (fst e) x))
