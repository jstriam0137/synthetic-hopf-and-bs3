{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.DivideEight where

-- A single parity detector for a lift of 4f implies divisibility by 8
-- for every period of f. No a priori finiteness is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; _·_; _+_)
open import Cubical.Data.Nat.Properties using (·-assoc; ·-comm; ·-identityʳ)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient; zero-charac-gen)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInjective)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Residues using (reduce)
open import StemThree.TwoPrimaryReadout using (multiply)

private
  Z2 = ℤGroup/ 2

  half : (n : ℕ) → n mod 2 ≡ 0 → n ≡ (quotient n / 2) · 2
  half n p = sym (≡remainder+quotient 2 n) ∙ cong (_+ 2 · (quotient n / 2)) p
    ∙ ·-comm 2 (quotient n / 2)

  module Test (G : Group₀) (f : fst G) where
    K : ℕ → Type₀
    K n = pos n ℤ[ G ]· f ≡ GroupStr.1g (snd G)
    grow : (n m : ℕ) → K n → K (n · m)
    grow n m p = cong (λ k → pos k ℤ[ G ]· f) (·-comm n m) ∙ multiply G f m n
      ∙ cong (pos m ℤ[ G ]·_) p ∙ rUnitℤ· G (pos m)

    module Given (test : (n : ℕ) → K (n · 4) → n mod 2 ≡ 0) where
      divide : (n : ℕ) → K n → n mod 8 ≡ 0
      divide n p = cong (_mod 8) (a ∙ cong (_· 2) (b ∙ cong (_· 2) c
        ∙ sym (·-assoc r 2 2)) ∙ sym (·-assoc r 4 2)) ∙ zero-charac-gen 8 r
        where
        j = quotient n / 2
        k = quotient j / 2
        r = quotient k / 2
        a : n ≡ j · 2
        a = half n (test n (grow n 4 p))
        b : j ≡ k · 2
        b = half j (test j (subst K (sym (·-assoc j 2 2)) (grow (j · 2) 2 (subst K a p))))
        c : k ≡ r · 2
        c = half k (test k (subst K (a ∙ cong (_· 2) b ∙ sym (·-assoc k 2 2)) p))

module At (G A B C : Group₀)
  (p : GroupHom A G) (q : GroupHom B A) (r : GroupHom C B)
  (ip : isInjective p) (iq : isInjective q) (ir : isInjective r)
  (f : G .fst) (u : A .fst) (v : B .fst) (w : C .fst)
  (pu : p .fst u ≡ f)
  (qv : q .fst v ≡ pos 2 ℤ[ A ]· u)
  (rw : r .fst w ≡ pos 2 ℤ[ B ]· v)
  (e : GroupHom C Z2) (ew : e .fst w ≡ fone) where

  abstract
    even : (n : ℕ) → pos (n · 4) ℤ[ G ]· f ≡ GroupStr.1g (snd G) → n mod 2 ≡ 0
    even n killed = sym (cong (_mod 2) (·-identityʳ n)) ∙ sym (reduce 1 fone n) ∙ cong fst contradiction
      where
      killed-u : pos (n · 4) ℤ[ A ]· u ≡ GroupStr.1g (A .snd)
      killed-u = ip _ (homPresℤ· p u (pos (n · 4)) ∙ cong (pos (n · 4) ℤ[ G ]·_) pu ∙ killed)
      killed-v : pos (n · 2) ℤ[ B ]· v ≡ GroupStr.1g (B .snd)
      killed-v = iq _ (homPresℤ· q v (pos (n · 2)) ∙ cong (pos (n · 2) ℤ[ A ]·_) qv
        ∙ sym (multiply A u (n · 2) 2) ∙ cong (λ k → pos k ℤ[ A ]· u) (sym (·-assoc n 2 2)) ∙ killed-u)
      killed-w : pos n ℤ[ C ]· w ≡ GroupStr.1g (C .snd)
      killed-w = ir _ (homPresℤ· r w (pos n) ∙ cong (pos n ℤ[ B ]·_) rw
        ∙ sym (multiply B v n 2) ∙ killed-v)
      contradiction : pos n ℤ[ Z2 ]· fone ≡ GroupStr.1g (Z2 .snd)
      contradiction = sym (cong (pos n ℤ[ Z2 ]·_) ew)
        ∙ sym (homPresℤ· e w (pos n))
        ∙ cong (e .fst) killed-w ∙ IsGroupHom.pres1 (e .snd)

    divides : (n : ℕ) → pos n ℤ[ G ]· f ≡ GroupStr.1g (snd G) → n mod 8 ≡ 0
    divides = Test.Given.divide G f even
