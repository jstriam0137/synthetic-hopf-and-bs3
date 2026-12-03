{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.AdemWordCancellation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; discreteℕ)
open import Cubical.Data.List using (List; []; _∷_; discreteList)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Base
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
open import HopfInvariantOne.Algebra.AdemRewriting using
  (Combination; single; zero-sum; _⊞_; scan; summands; next-word; bind)
import HopfInvariantOne.Algebra.PrimaryAdem as Primary
import HopfInvariantOne.Algebra.AdemRewritingSoundness as Sound

-- Every fuel value preserves evaluation, even when it stops before normal
-- form. Finite certificates below only need syntactic pair cancellation.
reduce-steps : ℕ → Word → Combination Word
reduce-steps zero w = single w
reduce-steps (suc n) w with scan w
... | inl _ = single w
... | inr r = bind (summands r) (λ k → reduce-steps n (next-word r k))

toggle : Word → List Word → List Word
toggle w [] = w ∷ []
toggle w (t ∷ ts) with discreteList discreteℕ w t
... | yes _ = ts
... | no _ = t ∷ toggle w ts

collect : Combination Word → List Word → List Word
collect zero-sum rest = rest
collect (single w) rest = toggle w rest
collect (u ⊞ v) rest = collect u (collect v rest)

normal-parity : ℕ → List Word → List Word
normal-parity n [] = []
normal-parity n (w ∷ ws) = collect (reduce-steps n w) (normal-parity n ws)

module At {ℓ : Level} (G : AbGroup ℓ) (act : Primary.SquareAction G)
  (twice-zero : (x : G .fst) → AbGroupStr._+_ (G .snd) x x ≡ AbGroupStr.0g (G .snd)) where
  private module A = AbGroupStr (G .snd)
  module S = Sound.Construction G act using (evaluate; linear-sum; rewrite-law; sum-bind; sum-cong)
  module With (x : G .fst) where
    value : Word → G .fst
    value w = S.evaluate w x
    read : List Word → G .fst
    read [] = A.0g
    read (w ∷ ws) = value w A.+ read ws
    private
      reduced : (n : ℕ) (w : Word) → value w ≡ S.linear-sum (reduce-steps n w) value
      reduced zero w = refl
      reduced (suc n) w with scan w
      ... | inl _ = refl
      ... | inr r = S.rewrite-law r x
        ∙ S.sum-cong (summands r) (λ k → value (next-word r k)) (λ k → S.linear-sum (reduce-steps n (next-word r k)) value) (λ k → reduced n (next-word r k))
        ∙ sym (S.sum-bind (summands r) (λ k → reduce-steps n (next-word r k)) value)
      toggled : (w : Word) (ts : List Word) → read (toggle w ts) ≡ value w A.+ read ts
      toggled w [] = refl
      toggled w (t ∷ ts) with discreteList discreteℕ w t
      ... | yes p = sym (cong (λ u → u A.+ (value t A.+ read ts)) (cong value p)
        ∙ A.+Assoc (value t) (value t) (read ts)
        ∙ cong (λ u → u A.+ read ts) (twice-zero (value t)) ∙ A.+IdL (read ts))
      ... | no _ = cong (A._+_ (value t)) (toggled w ts)
        ∙ A.+Assoc (value t) (value w) (read ts)
        ∙ cong (λ u → u A.+ read ts) (A.+Comm (value t) (value w))
        ∙ sym (A.+Assoc (value w) (value t) (read ts))
      collected : (u : Combination Word) (ts : List Word) →
        read (collect u ts) ≡ S.linear-sum u value A.+ read ts
      collected zero-sum ts = sym (A.+IdL (read ts))
      collected (single w) ts = toggled w ts
      collected (u ⊞ v) ts = collected u (collect v ts) ∙ cong (A._+_ _) (collected v ts)
        ∙ A.+Assoc _ _ _
    sound : (n : ℕ) (ws : List Word) → read (normal-parity n ws) ≡ read ws
    sound n [] = refl
    sound n (w ∷ ws) = collected (reduce-steps n w) (normal-parity n ws)
      ∙ cong₂ A._+_ (sym (reduced n w)) (sound n ws)
    cancels : (n : ℕ) (ws : List Word) → normal-parity n ws ≡ [] → read ws ≡ A.0g
    cancels n ws p = sym (sound n ws) ∙ cong read p
