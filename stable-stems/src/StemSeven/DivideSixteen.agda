{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.DivideSixteen where

-- The fourth obstruction forces the quotient of every period by
-- eight to be even. The established eight-divisibility is an input.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _·_; _+_)
open import Cubical.Data.Nat.Properties using (·-assoc; ·-comm)
open import Cubical.Data.Nat.Mod using (_mod_; remainder_/_; quotient_/_; ≡remainder+quotient; zero-charac-gen)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)

private
  factor : (n m : ℕ) → (remainder n / m) ≡ 0 → n ≡ (quotient n / m) · m
  factor n m p = sym (≡remainder+quotient m n) ∙ cong (_+ m · (quotient n / m)) p
    ∙ ·-comm m (quotient n / m)

module At (G A B C : Group₀)
  (p : GroupHom A G) (q : GroupHom B A) (r : GroupHom C B)
  (ip : isInjective p) (iq : isInjective q) (ir : isInjective r)
  (f : G .fst) (u : A .fst) (v : B .fst) (w : C .fst)
  (pu : p .fst u ≡ f)
  (qv : q .fst v ≡ pos 2 ℤ[ A ]· u)
  (rw : r .fst w ≡ pos 2 ℤ[ B ]· v)
  (test : (n : ℕ) → pos (n · 2) ℤ[ C ]· w ≡ GroupStr.1g (snd C) → n mod 2 ≡ 0) where
  private
    K : ℕ → Type₀
    K n = pos n ℤ[ G ]· f ≡ GroupStr.1g (snd G)
    even : (n : ℕ) → K (n · 8) → n mod 2 ≡ 0
    even n killed = test n killed-w
      where
      killed-u : pos (n · 8) ℤ[ A ]· u ≡ GroupStr.1g (A .snd)
      killed-u = ip _ (homPresℤ· p u (pos (n · 8)) ∙ cong (pos (n · 8) ℤ[ G ]·_) pu ∙ killed)
      killed-v : pos (n · 4) ℤ[ B ]· v ≡ GroupStr.1g (B .snd)
      killed-v = iq _ (homPresℤ· q v (pos (n · 4)) ∙ cong (pos (n · 4) ℤ[ A ]·_) qv
        ∙ sym (multiply A u (n · 4) 2) ∙ cong (λ k → pos k ℤ[ A ]· u) (sym (·-assoc n 4 2)) ∙ killed-u)
      killed-w : pos (n · 2) ℤ[ C ]· w ≡ GroupStr.1g (C .snd)
      killed-w = ir _ (homPresℤ· r w (pos (n · 2)) ∙ cong (pos (n · 2) ℤ[ B ]·_) rw
        ∙ sym (multiply B v (n · 2) 2) ∙ cong (λ k → pos k ℤ[ B ]· v) (sym (·-assoc n 2 2)) ∙ killed-v)

  abstract
    divides : (n : ℕ) → K n → n mod 8 ≡ 0 → n mod 16 ≡ 0
    divides n killed e = cong (_mod 16)
      (first ∙ cong (_· 8) second ∙ sym (·-assoc h 2 8)) ∙ zero-charac-gen 16 h
      where
      j h : ℕ
      j = quotient n / 8
      h = quotient j / 2
      first : n ≡ j · 8
      first = factor n 8 e
      second : j ≡ h · 2
      second = factor j 2 (even j (subst K first killed))
