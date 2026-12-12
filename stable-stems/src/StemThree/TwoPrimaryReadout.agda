{-# OPTIONS --safe --cubical --guardedness #-}
module StemThree.TwoPrimaryReadout where

-- Pure group calculation used after the geometric tower has been built.
-- Three injective fibre projections, followed by a mod-two evaluation,
-- distinguish twelve times the original element from zero.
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

abstract
  multiply : (G : Group₀) (x : G .fst) (a b : ℕ)
    → pos (a · b) ℤ[ G ]· x ≡ pos a ℤ[ G ]· (pos b ℤ[ G ]· x)
  multiply G x a b = cong (_ℤ[ G ]· x) (pos·pos a b ∙ ℤ·≡· (pos a) (pos b))
    ∙ homPresℤ· (powers , makeIsGroupHom (distrℤ· G x)) (pos b) (pos a)
    where
    powers : ℤ → G .fst
    powers = _ℤ[ G ]· x

module At (G A B C : Group₀)
  (p : GroupHom A G) (q : GroupHom B A) (r : GroupHom C B)
  (ip : isInjective p) (iq : isInjective q) (ir : isInjective r)
  (f : G .fst) (u : A .fst) (v : B .fst) (w : C .fst)
  (pu : p .fst u ≡ f)
  (qv : q .fst v ≡ pos 2 ℤ[ A ]· u)
  (rw : r .fst w ≡ pos 2 ℤ[ B ]· v)
  (e : GroupHom C Z2) (ew : e .fst w ≡ fone) where

  abstract
    twelve-nonzero : ¬ (pos 12 ℤ[ G ]· f ≡ GroupStr.1g (G .snd))
    twelve-nonzero killed = snotz (cong fst contradiction)
      where
      killed-u : pos 12 ℤ[ A ]· u ≡ GroupStr.1g (A .snd)
      killed-u = ip _ (homPresℤ· p u (pos 12) ∙ cong (pos 12 ℤ[ G ]·_) pu ∙ killed)
      killed-v : pos 6 ℤ[ B ]· v ≡ GroupStr.1g (B .snd)
      killed-v = iq _ (homPresℤ· q v (pos 6) ∙ cong (pos 6 ℤ[ A ]·_) qv
        ∙ sym (multiply A u 6 2) ∙ killed-u)
      killed-w : pos 3 ℤ[ C ]· w ≡ GroupStr.1g (C .snd)
      killed-w = ir _ (homPresℤ· r w (pos 3) ∙ cong (pos 3 ℤ[ B ]·_) rw
        ∙ sym (multiply B v 3 2) ∙ killed-v)
      contradiction : pos 3 ℤ[ Z2 ]· fone ≡ GroupStr.1g (Z2 .snd)
      contradiction = sym (cong (pos 3 ℤ[ Z2 ]·_) ew)
        ∙ sym (homPresℤ· e w (pos 3))
        ∙ cong (e .fst) killed-w ∙ IsGroupHom.pres1 (e .snd)
