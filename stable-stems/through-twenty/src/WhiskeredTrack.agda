{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module WhiskeredTrack where

-- Compare tracks after simultaneously changing both endpoints.
-- Equality after applying F is independent of these endpoint paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; lCancel; rCancel; assoc; symDistr; cong-∙)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Nat.Base using (ℕ; suc; zero; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid; Susp∙; suspFun∙; suspFun)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open ST using (∣_∣₂; ∥_∥₂)

private variable
  A B C : Type₀

Kills : {A B : Type₀} → (A → B) → (x : A) → Type₀
Kills F x = (p : x ≡ x) → ∣ cong F p ∣₂ ≡ ∣ refl ∣₂

abstract
  via : {F : A → B} (x : A) (U : A → A) (V : B → B) →
    ((y : A) → V (F (U y)) ≡ F y) → Kills F (U x) → Kills F x
  via {F = F} x U V hom k = subst (λ H → Kills H x) (funExt hom)
    (λ p → cong (ST.map (cong V)) (k (cong U p)))

  compare : {F : A → B} {x y : A} → Kills F x →
    (p q : x ≡ y) → ∣ cong F p ∣₂ ≡ ∣ cong F q ∣₂
  compare {F = F} {x} k = J
    (λ y p → (q : x ≡ y) → ∣ cong F p ∣₂ ≡ ∣ cong F q ∣₂) (λ q → sym (k q))

  rebase : {a b c d : A} (F : A → B) (s : a ≡ b) (t : c ≡ d) (p q : b ≡ c) →
    ∣ cong F (s ∙ p ∙ t) ∣₂ ≡ ∣ cong F (s ∙ q ∙ t) ∣₂ → ∣ cong F p ∣₂ ≡ ∣ cong F q ∣₂
  rebase {a = a} {b} {c} {d} F s t p q e = sym (inv p) ∙ cong (ST.map pull) e ∙ inv q
    where
    pull : F a ≡ F d → F b ≡ F c
    pull = λ z → (sym (cong F s) ∙ z) ∙ sym (cong F t)
    inv : (u : b ≡ c) → ∣ pull (cong F (s ∙ u ∙ t)) ∣₂ ≡ ∣ cong F u ∣₂
    inv u = cong ∣_∣₂ (cong pull (cong-∙ F s (u ∙ t) ∙ cong (cong F s ∙_) (cong-∙ F u t))
      ∙ cong (_∙ sym (cong F t)) (compPathl-cancel (sym (cong F s)) (cong F u ∙ cong F t))
      ∙ compPathr-cancel (sym (cong F t)) (cong F u))

  undo : {a b : A} (F : A → B) (s : a ≡ b) (p : b ≡ b) →
    ∣ cong F s ∣₂ ≡ ∣ cong F (s ∙ p) ∣₂ → ∣ cong F p ∣₂ ≡ ∣ refl ∣₂
  undo F s p e = rebase F s refl p refl (cong ∣_∣₂ (cong (cong F) (cong (s ∙_) (sym (rUnit p))))
    ∙ sym e ∙ cong ∣_∣₂ (cong (cong F) (rUnit s ∙ cong (s ∙_) (rUnit refl))))

  cancel : {a b : A} (p q : a ≡ b) → sym p ∙ q ≡ refl → p ≡ q
  cancel p q h = rUnit p ∙ cong (p ∙_) (sym h)
      ∙ assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

  delta : (F : A → B) {x b : A} {c : B}
    (t : F b ≡ c) (p q : x ≡ b) →
    sym (cong F p ∙ t) ∙ (cong F q ∙ t) ≡ sym t ∙ cong F (sym p ∙ q) ∙ t
  delta F t p q = cong (_∙ (cong F q ∙ t)) (symDistr (cong F p) t)
    ∙ sym (assoc _ _ _) ∙ cong (sym t ∙_) (assoc _ _ _)
    ∙ cong (λ r → sym t ∙ r ∙ t) (sym (cong-∙ F (sym p) q))
