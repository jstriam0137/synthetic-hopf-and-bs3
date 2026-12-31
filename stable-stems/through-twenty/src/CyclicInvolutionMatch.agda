{-# OPTIONS --safe --cubical --guardedness #-}
module CyclicInvolutionMatch where

-- A cyclic group of even order has at most one nonidentity involution.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat.Properties using (·-comm)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)

module At {G : Group₀} (n : ℕ) (e : GroupEquiv (ℤGroup/ suc n) G) (m : ℕ) (s : 2 · m ≡ suc n) where
  module C = Chart n G e
  private
    module A = GroupStr (snd G)
    u = pos m ℤ[ G ]· C.generator

    abstract
      two : Period 2 G u
      two = sym (multiply G C.generator 2 m) ∙ cong (λ k → pos k ℤ[ G ]· C.generator) s ∙ C.period _

      cases : (k : ℕ) → (pos k ℤ[ G ]· u ≡ A.1g) ⊎ (pos k ℤ[ G ]· u ≡ u)
      cases zero = inl refl
      cases (suc k) with cases k
      ... | inl a = inr (cong (u A.·_) a ∙ A.·IdR u)
      ... | inr b = inl (cong (u A.·_) (b ∙ sym (A.·IdR u)) ∙ two)

      mark : (x : fst G) → Period 2 G x → ¬ (x ≡ A.1g) → x ≡ u
      mark x p h = let z , r = C.divide 1 m s x p
                       k = fst (invEq (fst e) z)
                       path : pos k ℤ[ G ]· u ≡ x
                       path = sym (multiply G C.generator k m)
                         ∙ cong (λ n → pos n ℤ[ G ]· C.generator) (·-comm k m)
                         ∙ multiply G C.generator m k
                         ∙ cong (pos m ℤ[ G ]·_) (C.generates z) ∙ r
                   in pick (pos k ℤ[ G ]· u) path (cases k)
        where
        pick : (v : fst G) → v ≡ x → (v ≡ A.1g) ⊎ (v ≡ u) → x ≡ u
        pick v p (inl a) = Empty.rec (h (sym p ∙ a))
        pick v p (inr b) = sym p ∙ b

  abstract
    unique : (x y : fst G) → Period 2 G x → Period 2 G y →
      ¬ (x ≡ A.1g) → ¬ (y ≡ A.1g) → x ≡ y
    unique x y p q h k = mark x p h ∙ sym (mark y q k)
