{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OddAnnihilator where

-- Remove powers of two from a bound on the image of a multiple.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInIm)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse; two; eight; sixteen; compose)
open import StemThree.FiniteFamilyBound
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open IsGroupHom

module Parameters (a₂ a₄ a₈ a₁₆ a₂₅₆ : ℕ)
    (u₂ : (n : ℕ) → Inverse (suc (2 · n)) a₂)
    (u₄ : (n : ℕ) → Inverse (suc (2 · n)) a₄)
    (u₈ : (n : ℕ) → Inverse (suc (2 · n)) a₈)
    (u₁₆ : (n : ℕ) → Inverse (suc (2 · n)) a₁₆)
    (u₂₅₆ : (n : ℕ) → Inverse (suc (2 · n)) a₂₅₆) where
  private
    module Scale (B : Group₀) where
      s : ℕ → fst B → fst B
      s k = pos k ℤ[ B ]·_
      small = s a₂ ∘ s a₁₆ ∘ s a₄
      big = s a₈ ∘ s (3 · a₈) ∘ small

  module At {D A B : Group₀} (comm : Comm B) (E : GroupHom D A) (h : GroupHom A B)
      (onto : (x : fst B) → isInIm h (pos a₂ ℤ[ B ]· x))
      (descend : (x : fst A) → isInIm E (Scale.big A x))
      (k : ℕ) (limit : (x : fst D) → Period (a₂₅₆ · k) B (fst h (fst E x))) where
    private
      module M = Scale A
      open Scale B
      module Y = GroupStr (snd B)

      abstract
        scale : (u : fst A) → fst h (M.big u) ≡ big (fst h u)
        scale u = homPresℤ· h _ (pos a₈)
          ∙ cong (s a₈) (homPresℤ· h _ (pos (3 · a₈))
          ∙ cong (s (3 · a₈)) (homPresℤ· h _ (pos a₂)
          ∙ cong (s a₂) (homPresℤ· h _ (pos a₁₆)
          ∙ cong (s a₁₆) (homPresℤ· h u (pos a₄)))))

        integral : (x : fst B) → Period (a₂₅₆ · k) B (big (s a₂ x))
        integral x = T.rec (Y.is-set _ _) (λ { (v , t) → T.rec (Y.is-set _ _) (λ { (z , p) →
          cong (s (a₂₅₆ · k)) (sym (cong (fst h) p ∙ scale v ∙ cong big t)) ∙ limit z })
          (descend v) }) (onto x)

      module AtOdd (n : ℕ) where
        m = suc (2 · n)
        abstract
          times : (l : ℕ) {y : fst B} → Period m B y → Period m B (s l y)
          times l {y} q = send {n = m} (Torsion.scale B comm l) y q

          cancel : (l : ℕ) (a : Inverse m l) (y : fst B) → Period m B y →
            (t : ℕ) → Period t B (s l y) → Period t B y
          cancel l (i , undo) y q t e = cong (s t) (sym (undo B y q))
            ∙ send {n = t} (Torsion.scale B comm i) _ e

          peel : (l : ℕ) (a : Inverse m l) (y : fst B) → Period m B y →
            (t : ℕ) → Period (l · t) B y → Period t B y
          peel l a y q t e = cancel l a y q t (sym (multiply B y t l)
            ∙ cong (λ j → s j y) (Cubical.Data.Nat.·-comm t l) ∙ e)

          result : (x : fst B) → Period m B x → Period (k · 3) B x
          result x q = cancel a₂ (u₂ n) x q (k · 3)
            (cancel a₄ (u₄ n) y q₁ (k · 3)
            (cancel a₁₆ (u₁₆ n) z q₂ (k · 3)
            (cancel a₂ (u₂ n) w q₃ (k · 3)
            (cancel a₈ (u₈ n) v q₄ (k · 3)
            (multiply B (s a₈ v) k 3 ∙ cong (s k) (sym (multiply B v 3 a₈))
            ∙ cancel a₈ (u₈ n) u q₅ k
              (peel a₂₅₆ (u₂₅₆ n) (big y) (times a₈ q₅) k (integral x)))))))
            where
            y z w v u : fst B
            y = s a₂ x
            z = s a₄ y
            w = s a₁₆ z
            v = s a₂ w
            u = s (3 · a₈) v
            q₁ : Period m B y
            q₁ = times a₂ q
            q₂ : Period m B z
            q₂ = times a₄ q₁
            q₃ : Period m B w
            q₃ = times a₁₆ q₂
            q₄ : Period m B v
            q₄ = times a₂ q₃
            q₅ : Period m B u
            q₅ = times (3 · a₈) q₄
    open AtOdd public using (result)
open Parameters 2 4 8 16 256 two
  (λ n → compose {m = 2} {n = 2} (two n) (two n)) eight sixteen
  (λ n → compose {m = 16} {n = 16} (sixteen n) (sixteen n)) public
