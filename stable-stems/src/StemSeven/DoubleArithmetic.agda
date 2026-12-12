{-# OPTIONS --safe --cubical --guardedness #-}
-- Adapted from StemThree.TwoPrimaryReadout for the seventh stem.
module StemSeven.DoubleArithmetic where

-- Two injective projections and an evaluation on the doubled lift
-- exclude multiples twice an odd integer.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _·_)
open import Cubical.Data.Nat.Properties using (snotz)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Int.Properties using (pos·pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)

private Z2 = ℤGroup/ 2
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)

open import StemThree.TwoPrimaryReadout using (multiply)

module At (G A B : Group₀)
  (p : GroupHom A G) (q : GroupHom B A)
  (ip : isInjective p) (iq : isInjective q)
  (f : G .fst) (u : A .fst) (v : B .fst)
  (pu : p .fst u ≡ f)
  (qv : q .fst v ≡ pos 2 ℤ[ A ]· u)
  (e : GroupHom B Z2) (ev : e .fst v ≡ fone) where

  abstract
    nonzero : (m : ℕ) → pos m ℤ[ Z2 ]· fone ≡ fone
      → ¬ (pos (m · 2) ℤ[ G ]· f ≡ GroupStr.1g (G .snd))
    nonzero m odd killed = snotz (cong fst contradiction)
      where
      killed-u : pos (m · 2) ℤ[ A ]· u ≡ GroupStr.1g (A .snd)
      killed-u = ip _ (homPresℤ· p u (pos (m · 2)) ∙ cong (pos (m · 2) ℤ[ G ]·_) pu ∙ killed)
      killed-v : pos m ℤ[ B ]· v ≡ GroupStr.1g (B .snd)
      killed-v = iq _ (homPresℤ· q v (pos m) ∙ cong (pos m ℤ[ A ]·_) qv
        ∙ sym (multiply A u m 2) ∙ killed-u)
      contradiction : fone ≡ GroupStr.1g (Z2 .snd)
      contradiction = sym odd ∙ sym (cong (pos m ℤ[ Z2 ]·_) ev)
        ∙ sym (homPresℤ· e v (pos m))
        ∙ cong (e .fst) killed-v ∙ IsGroupHom.pres1 (e .snd)
