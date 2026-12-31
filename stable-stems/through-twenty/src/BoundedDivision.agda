{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BoundedDivision where

-- Multiplication by p, if onto on a group of bounded exponent, is
-- also injective. Repetition among powers modulo a single positive
-- exponent suffices, without deciding equality on the group itself.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fsuc; toℕ-injective)
open import Cubical.Data.Fin.Properties using (pigeonhole-special)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import RelativeMultiple using (Killed; Divisible)
open import PrimaryVanishing using (Free)

module On (p : ℕ) (G : Group₀) (div : Divisible p G) where
  private
    module A = GroupStr (snd G)
    pow : ℕ → fst G → fst G
    pow n x = pos (p ^ n) ℤ[ G ]· x

    abstract
      enter : (n : ℕ) (x : fst G) → pow (suc n) x ≡ pow n (pos p ℤ[ G ]· x)
      enter n x = cong (λ j → pos j ℤ[ G ]· x) (·-comm p (p ^ n))
        ∙ multiply G x (p ^ n) p

      separate : (n : ℕ) → ((x : fst G) → pow 0 x ≡ pow (suc n) x) → Free p G
      separate n q x t = sym (A.·IdR x) ∙ q x ∙ enter n x
        ∙ cong (pow n) t ∙ rUnitℤ· G (pos (p ^ n))

      collide : (n : ℕ) (i j : Fin n) → ¬ i ≡ j →
        ((x : fst G) → pow (fst i) x ≡ pow (fst j) x) → Free p G
      collide (suc n) (0 , _) (0 , _) ne _ = Empty.rec (ne (toℕ-injective {k = suc n} refl))
      collide (suc n) (0 , _) (suc j , _) _ q = separate j q
      collide (suc n) (suc i , _) (0 , _) _ q = separate i λ x → sym (q x)
      collide (suc n) (suc i , a) (suc j , b) ne q = collide n (i , a) (j , b)
        (λ t → ne (cong (fsuc {k = n}) t)) λ x →
        T.rec (A.is-set _ _) (λ { (v , t) → cong (pow i) (sym t)
          ∙ sym (enter i v) ∙ q v ∙ enter j v ∙ cong (pow j) t }) (div x)

    module Bound (n : ℕ) (k : Killed (suc (suc n)) G) where
      C = ℤGroup/ suc (suc n)
      label : Fin (suc (suc (suc n))) → Fin (suc (suc n))
      label i = pos (p ^ fst i) ℤ[ C ]· (1 , tt)
      module B (x : fst G) = Generated G x (suc n) (k x)
      abstract
        read : (x : fst G) (i : Fin (suc (suc (suc n)))) → fst (B.hom x) (label i) ≡ pow (fst i) x
        read x i = homPresℤ· (B.hom x) (1 , tt) (pos (p ^ fst i))
          ∙ cong (pos (p ^ fst i) ℤ[ G ]·_) (A.·IdR x)

        free : Free p G
        free = let i , j , ne , t = pigeonhole-special {n = suc (suc n)} label
          in collide (suc (suc (suc n))) i j ne
            (λ x → sym (read x i) ∙ cong (fst (B.hom x)) t ∙ read x j)

  abstract
    cancel : (n : ℕ) → Killed (suc n) G → Free p G
    cancel zero k x _ = sym (A.·IdR x) ∙ k x
    cancel (suc n) = Bound.free n
