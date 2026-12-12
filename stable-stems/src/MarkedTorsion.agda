{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MarkedTorsion where

-- A marked cyclic kernel lets us compute a coefficient of a given
-- class and detect every signed multiple of the marked element.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-identityʳ)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import StemSeven.Residues using (reduce)
open import StemThree.TwoPrimaryReadout using (multiply)

module Chart (n : ℕ) (A : Group₀) (L : GroupHom A A)
  (e : GroupEquiv (ℤGroup/ suc (suc n)) (kerGroup L)) where
  p = suc (suc n)
  private
    module H = GroupStr (snd A)
    one : Fin p
    one = 1 , tt
    g : GroupHom (ℤGroup/ p) A
    g = (λ i → fst (fst (fst e) i)) , makeIsGroupHom
      (λ i j → cong fst (IsGroupHom.pres· (snd e) i j))

  marked : fst A
  marked = fst g one

  private
    residue : (d : ℕ) → fst (pos d ℤ[ ℤGroup/ p ]· one) ≡ d mod p
    residue d = reduce (suc n) one d ∙ cong (_mod p) (·-identityʳ d)

    positive : (d : ℤ) → d ℤ[ A ]· marked ≡ H.1g → pos (abs d) ℤ[ A ]· marked ≡ H.1g
    positive (pos d) q = q
    positive (negsuc d) q = sym (GroupTheory.invInv A _)
      ∙ cong H.inv (sym (ℤ·-negsuc A d marked) ∙ q) ∙ GroupTheory.inv1g A

  abstract
    detects : (d : ℤ) → d ℤ[ A ]· marked ≡ H.1g → abs d mod p ≡ 0
    detects d q = sym (residue (abs d)) ∙ cong fst
      (sym (retEq (fst e) _) ∙ cong (invEq (fst e))
        (kerGroup≡ L (homPresℤ· g one (pos (abs d)) ∙ positive d q)
        ∙ sym (IsGroupHom.pres1 (snd e))) ∙ retEq (fst e) (0 , tt))

    evaluate : (i : Fin p) → fst g i ≡ pos (fst i) ℤ[ A ]· marked
    evaluate i = cong (fst g) (sym (toℕ-injective {k = p} (residue (fst i)
      ∙ <→mod≡id (fst i) p (<ᵗ→< {n = fst i} {m = p} (snd i)))))
      ∙ homPresℤ· g one (pos (fst i))

  module Read (x : fst A) (in-kernel : fst L x ≡ H.1g) where
    index : Fin p
    index = invEq (fst e) (x , in-kernel)

    abstract
      computes : x ≡ pos (fst index) ℤ[ A ]· marked
      computes = sym (cong fst (secEq (fst e) (x , in-kernel))) ∙ evaluate index

      zero : fst index ≡ 0 → x ≡ H.1g
      zero h = computes ∙ cong (λ j → pos j ℤ[ A ]· marked) h

      scaled : (y : fst A) (k : ℕ) → marked ≡ pos k ℤ[ A ]· y →
        x ≡ pos (fst index · k) ℤ[ A ]· y
      scaled y k h = computes ∙ cong (pos (fst index) ℤ[ A ]·_) h
        ∙ sym (multiply A y (fst index) k)
