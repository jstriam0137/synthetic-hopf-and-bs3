{-# OPTIONS --safe --cubical --guardedness #-}
-- Adapted from StemThree.TwoPrimaryReadout.
module StemSeven.FourthArithmetic where

-- Pure group calculation used after the geometric tower has been built.
-- Three injective fibre projections and an obstruction to 30w = 0
-- distinguish one hundred and twenty times the original element from zero.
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
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; ℤ·≡·)

open import StemThree.TwoPrimaryReadout using (multiply)

module At (G A B C : Group₀)
  (p : GroupHom A G) (q : GroupHom B A) (r : GroupHom C B)
  (ip : isInjective p) (iq : isInjective q) (ir : isInjective r)
  (f : G .fst) (u : A .fst) (v : B .fst) (w : C .fst)
  (pu : p .fst u ≡ f)
  (qv : q .fst v ≡ pos 2 ℤ[ A ]· u)
  (rw : r .fst w ≡ pos 2 ℤ[ B ]· v)
  (nonzero : ¬ (pos 30 ℤ[ C ]· w ≡ GroupStr.1g (C .snd))) where

  abstract
    limit : ¬ (pos 120 ℤ[ G ]· f ≡ GroupStr.1g (G .snd))
    limit killed = nonzero killed-w
      where
      killed-u : pos 120 ℤ[ A ]· u ≡ GroupStr.1g (A .snd)
      killed-u = ip _ (homPresℤ· p u (pos 120) ∙ cong (pos 120 ℤ[ G ]·_) pu ∙ killed)
      killed-v : pos 60 ℤ[ B ]· v ≡ GroupStr.1g (B .snd)
      killed-v = iq _ (homPresℤ· q v (pos 60) ∙ cong (pos 60 ℤ[ A ]·_) qv
        ∙ sym (multiply A u 60 2) ∙ killed-u)
      killed-w : pos 30 ℤ[ C ]· w ≡ GroupStr.1g (C .snd)
      killed-w = ir _ (homPresℤ· r w (pos 30) ∙ cong (pos 30 ℤ[ B ]·_) rw
        ∙ sym (multiply B v 30 2) ∙ killed-v)
