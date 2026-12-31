{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module WhiteheadCommutes where

-- The adjoint of the Whitehead square on a smash coordinate is
-- trivial precisely when the two meridian loops commute. Cancel the
-- constant path from the join coordinates before comparing the orders.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit; assoc; cong-∙)
open import Cubical.Foundations.Path using (compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; σ-invSphere)
open import Cubical.HITs.Sn.Multiplication using (_⌣S_)
import WhiteheadDifference

abstract
  reverse-right : {X : Type₀} {x : X} (q p : x ≡ x) → q ∙ sym p ≡ sym p ∙ q → q ∙ p ≡ p ∙ q
  reverse-right q p e = cong (_∙ p) (sym (compPathl-cancel p q) ∙ cong (p ∙_) (sym e))
    ∙ sym (assoc p _ p) ∙ cong (p ∙_) (compPathr-cancel p q)

module At (k : ℕ) where
  open WhiteheadDifference.At k public
  module Pair (a d : S₊ n) where
    private
      u = σ a
      v = σ d
      l = c ∙ v ∙ sym u
      r = c ∙ sym u ∙ v
      t = fst w (a ⌣S d)
      abstract
        edge : t ∙ l ≡ r
        edge = cong (λ z → t ∙ c ∙ v ∙ z) (sym (σ-invSphere k a))
          ∙ difference a d ∙ cong (λ z → c ∙ z ∙ v) (σ-invSphere k a)

    abstract
      read-after : {Z : Type₀} (f : S₊ (suc n) → Z) → cong f t ≡ refl →
        cong f u ∙ cong f v ≡ cong f v ∙ cong f u
      read-after f p = sym (reverse-right (cong f v) (cong f u)
        (sym (compPathl-cancel (sym (cong f c)) _) ∙ cong (sym (cong f c) ∙_)
          (sym (cong-∙ f c (v ∙ sym u) ∙ cong (cong f c ∙_) (cong-∙ f v (sym u)))
          ∙ lUnit (cong f l) ∙ cong (_∙ cong f l) (sym p)
          ∙ sym (cong-∙ f t l) ∙ cong (cong f) edge
          ∙ cong-∙ f c (sym u ∙ v) ∙ cong (cong f c ∙_) (cong-∙ f (sym u) v))
          ∙ compPathl-cancel (sym (cong f c)) _))

      read : t ≡ refl → u ∙ v ≡ v ∙ u
      read = read-after (λ x → x)

      write-after : {Z : Type₀} (f : S₊ (suc n) → Z) →
        cong f u ∙ cong f v ≡ cong f v ∙ cong f u → cong f t ≡ refl
      write-after f p = sym (compPathr-cancel (sym (cong f l)) (cong f t))
        ∙ cong (_∙ sym (cong f l))
            (sym (cong-∙ f t l) ∙ cong (cong f) edge
            ∙ cong-∙ f c (sym u ∙ v) ∙ cong (cong f c ∙_)
                (cong-∙ f (sym u) v ∙ sym (reverse-right (cong f v) (sym (cong f u)) (sym p))
                  ∙ sym (cong-∙ f v (sym u)))
            ∙ sym (cong-∙ f c (v ∙ sym u)) ∙ lUnit (cong f l))
        ∙ compPathr-cancel (sym (cong f l)) refl

      write : u ∙ v ≡ v ∙ u → t ≡ refl
      write = write-after (λ x → x)
