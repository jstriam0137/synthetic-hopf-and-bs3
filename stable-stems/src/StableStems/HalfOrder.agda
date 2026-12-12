{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.HalfOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm; ·-identityʳ; ·-identityˡ; inj-sm·)
open import Cubical.Data.Nat.Order using (<-·ʳ)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Nat.Mod using (_mod_; <→mod≡id; zero-charac-gen)
open import Cubical.Data.Fin.Base using (toℕ-injective)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Residues using (reduce)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (finite-equivalence)
import StemThree.CyclicPower as Power

-- A boundary class whose k-fold multiples vanish exactly when 2k
-- kills a marked cyclic generator has half its order. A bound on the
-- whole boundary group then exhibits its finite coordinates.
module FromDoubles (n : ℕ) {G D : Group₀} (x : fst G) (b : fst D) where
  private
    d = suc (suc n)
    m = d · 2
    module S = GroupStr (snd G)
    module B = GroupStr (snd D)
    one : fst (ℤGroup/ m)
    one = 1 , tt
    X : ℕ → Type₀
    X k = pos (k · 2) ℤ[ G ]· x ≡ S.1g
    Y : ℕ → Type₀
    Y k = pos k ℤ[ D ]· b ≡ B.1g

  module Chart (e : GroupEquiv (ℤGroup/ m) G) (at-one : fst (fst e) one ≡ x)
    (down : X d → Y d) (up : (k : ℕ) → Y k → X k) (bound : Bound d (fst D)) where
    private
      f = GroupEquiv→GroupHom e
      read = GroupEquiv→GroupHom (invGroupEquiv e)
      abstract
        read-one : fst read x ≡ one
        read-one = cong (invEq (fst e)) (sym at-one) ∙ retEq (fst e) one

        period : Y d
        period = down (cong (pos m ℤ[ G ]·_) (sym at-one) ∙ sym (homPresℤ· f one (pos m))
          ∙ cong (fst f) (toℕ-injective {k = m} (reduce _ one m
            ∙ cong (_mod m) (·-comm m 1) ∙ zero-charac-gen m 1)) ∙ IsGroupHom.pres1 (snd f))

      module P = Power.Generated D b (suc n) period

      abstract
        injective : isInjective P.hom
        injective (k , small) p = toℕ-injective {k = d}
          (inj-sm· {m = 1} {l = k} {n = 0} (·-comm 2 k ∙ double-zero))
          where
          j : ℕ
          j = k · 2
          zero-residue : j mod m ≡ 0
          zero-residue = cong (_mod m) (sym (·-identityʳ j)) ∙ sym (reduce _ one j)
            ∙ cong fst (cong (pos j ℤ[ ℤGroup/ m ]·_) (sym read-one)
              ∙ sym (homPresℤ· read x (pos j)) ∙ cong (fst read) (up k p)
              ∙ IsGroupHom.pres1 (snd read))
          double-zero : j ≡ 0
          double-zero = sym (<→mod≡id j m (<-·ʳ {k = 1} (<ᵗ→< {n = k} {m = d} small))) ∙ zero-residue

    equivalence : GroupEquiv (ℤGroup/ d) D
    equivalence = (P.map , finite-equivalence B.is-set bound P.map (isInjective→isMono P.hom injective))
      , snd P.hom

    marked : fst (fst equivalence) (1 , tt) ≡ b
    marked = B.·IdR b
