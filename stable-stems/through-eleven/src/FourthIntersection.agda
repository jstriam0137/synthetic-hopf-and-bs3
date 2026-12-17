{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthIntersection where

-- A cyclic boundary in a split group. An element in the second
-- summand killed by two and by suspension must be a quadruple.
-- The first coordinate of the comparison relation is twice a
-- generator of C₁₂₀. Its second coordinate need not be computed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; ·-assoc; ·-comm; inj-sm·; isSetℕ)
  renaming (_·_ to _*_)
open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; ≡remainder+quotient)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Properties using (ℤ·isHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
import CyclicIntersection

open IsGroupHom
Div : (A : Group₀) → ℕ → fst A → Type₀
Div A n x = T.∥ Σ[ y ∈ fst A ] pos n ℤ[ A ]· y ≡ x ∥₁

module With {A B D F : Group₀} (c : Comm D) (e : GroupEquiv (ℤGroup/ 120) B)
  (top : GroupHom A B) (bottom : GroupHom A D)
  (j : GroupHom A F) (deep : (u : fst A) → isInKer j u → Div A 8 u)
  (z : fst A) (mark : fst top z ≡ pos 2 ℤ[ B ]· Chart.generator 119 B e) where
  private
    module C = Chart 119 B e
    module A = GroupStr (snd A)
    module B = GroupStr (snd B)
    module D = GroupStr (snd D)
    module F = GroupStr (snd F)
    Z = fst j z
    m : ℕ → fst A
    m n = pos n ℤ[ A ]· z
    q : ℕ → ℕ
    q n = quotient (30 * n) / 120
    four = Torsion.scale D c 4

    abstract
      top-killed : (u : fst A) → isInKer j u → pos 15 ℤ[ B ]· fst top u ≡ B.1g
      top-killed u k = T.rec (B.is-set _ _) (λ { (v , t) →
        cong (pos 15 ℤ[ B ]·_) (cong (fst top) (sym t) ∙ homPresℤ· top v (pos 8))
          ∙ sym (multiply B (fst top v) 15 8) ∙ C.period _ }) (deep u k)

      residue : (n : ℕ) (u : fst A) → isInKer j u → fst top u ≡ fst top (m n) →
        4 * q n ≡ n
      residue n u k p = inj-sm· {m = 29} {l = 4 * q n} {n = n}
        (·-assoc 30 4 (q n) ∙ cong (λ l → l Cubical.Data.Nat.+ (120 * q n)) (sym r)
          ∙ ≡remainder+quotient 120 (30 * n))
        where
        r : (30 * n) mod 120 ≡ 0
        r = C.detect (30 * n)
          (cong (λ l → pos l ℤ[ B ]· C.generator)
             (sym (·-assoc 15 2 n) ∙ cong (15 *_) (·-comm 2 n) ∙ ·-assoc 15 n 2)
          ∙ multiply B C.generator (15 * n) 2
          ∙ cong (pos (15 * n) ℤ[ B ]·_) (sym mark)
          ∙ multiply B (fst top z) 15 n
          ∙ cong (pos 15 ℤ[ B ]·_) (sym (homPresℤ· top z (pos n)) ∙ sym p)
          ∙ top-killed u k)

      periods : (n : ℕ) → pos n ℤ[ F ]· Z ≡ F.1g → Σ[ l ∈ ℕ ] 4 * l ≡ n
      periods n p = q n , residue n (m n) (homPresℤ· j z (pos n) ∙ p) refl

      term : (n : ℕ) → 4 * q n ≡ n → Div D 4 (fst bottom (m n))
      term n p = T.∣ pos (q n) ℤ[ D ]· fst bottom z ,
        sym (multiply D (fst bottom z) 4 (q n)) ∙ cong (λ l → pos l ℤ[ D ]· fst bottom z) p
          ∙ sym (homPresℤ· bottom z (pos n)) ∣₁

      kernel : (u : fst A) → isInKer j u → Div D 4 (fst bottom u)
      kernel u k = T.map (λ { (v , t) → pos 2 ℤ[ D ]· fst bottom v ,
        sym (multiply D (fst bottom v) 4 2) ∙ sym (homPresℤ· bottom v (pos 8))
          ∙ cong (fst bottom) t }) (deep u k)

      read : (x : fst A) → isInKer top x → (n : ℕ) → pos n ℤ[ F ]· Z ≡ fst j x →
        Div D 4 (fst bottom x)
      read x low n t = T.map2 (λ { (a , p) (b , r) → D.inv a D.· b ,
        pres· (snd four) (D.inv a) b
        ∙ cong₂ D._·_ (presinv (snd four) a ∙ cong D.inv p) r
        ∙ GroupTheory.·CancelL D (fst bottom u) (D.·Assoc _ _ _ ∙ cong (D._· fst bottom (m n)) (D.·InvR _) ∙ D.·IdL _ ∙ sym (cong (fst bottom) (sym (A.·Assoc _ _ _) ∙ cong (m n A.·_) (A.·InvL x) ∙ A.·IdR _) ) ∙ pres· (snd bottom) u x)
        }) (kernel u null) (term n (residue n u null high))
        where
        u : fst A
        u = m n A.· A.inv x
        null : isInKer j u
        null = pres· (snd j) _ _ ∙ cong₂ F._·_ (homPresℤ· j z (pos n) ∙ t)
          (presinv (snd j) x) ∙ F.·InvR _
        high : fst top u ≡ fst top (m n)
        high = pres· (snd top) _ _ ∙ cong (fst top (m n) B.·_)
          (presinv (snd top) x ∙ cong B.inv low ∙ GroupTheory.inv1g B) ∙ B.·IdR _

  abstract
    intersection : (x : fst A) → isInKer top x → pos 2 ℤ[ A ]· x ≡ A.1g →
      (g : fst F) → pos 240 ℤ[ F ]· g ≡ F.1g → (i k : ℕ) →
      pos i ℤ[ F ]· g ≡ fst j x → pos k ℤ[ F ]· g ≡ Z → Div D 4 (fst bottom x)
    intersection x low two g per i k a b =
      read x low (fst r) (snd r)
      where
      twice : pos 2 ℤ[ F ]· fst j x ≡ F.1g
      twice = sym (homPresℤ· j x (pos 2)) ∙ cong (fst j) two ∙ pres1 (snd j)
      r : Σ[ n ∈ ℕ ] pos n ℤ[ F ]· Z ≡ fst j x
      r = CyclicIntersection.In.intersection F (fst j x) Z twice periods g per i k a b
