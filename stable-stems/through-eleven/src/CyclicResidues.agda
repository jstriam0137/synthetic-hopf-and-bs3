{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CyclicResidues where

-- The marked equivalence is reduction modulo each factor.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; ·-identityʳ)
open import Cubical.Data.Int using (pos; pos·pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import Cyclic504 using (P; chart; one)

private
  project : (k : ℕ) → GroupHom ℤGroup (ℤGroup/ suc k)
  project k = ℤ→Fin k , isHomℤ→Fin k

  q : GroupHom ℤGroup P
  q = compGroupHom (project 503) (GroupEquiv→GroupHom chart)
  r : GroupHom ℤGroup P
  fst r = λ z → ℤ→Fin 7 z , ℤ→Fin 8 z , ℤ→Fin 6 z
  snd r = makeIsGroupHom λ x y → λ i →
    IsGroupHom.pres· (snd (project 7)) x y i ,
    IsGroupHom.pres· (snd (project 8)) x y i ,
    IsGroupHom.pres· (snd (project 6)) x y i

  abstract
    evaluate : (h : GroupHom ℤGroup P) (n : ℕ) →
      pos n ℤ[ P ]· fst h (pos 1) ≡ fst h (pos n)
    evaluate h n = sym (homPresℤ· h (pos 1) (pos n))
      ∙ cong (fst h) (sym (ℤ·≡· (pos n) (pos 1)) ∙ sym (pos·pos n 1) ∙ cong pos (·-identityʳ n))

abstract
  residues : (n : ℕ) → fst (fst chart) (ℤ→Fin 503 (pos n)) ≡
    (ℤ→Fin 7 (pos n) , ℤ→Fin 8 (pos n) , ℤ→Fin 6 (pos n))
  residues n = sym (evaluate q n) ∙ cong (pos n ℤ[ P ]·_) one ∙ evaluate r n
