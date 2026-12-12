{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.JoinSwap where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; cong-∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; isSetℕ; +-comm)
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication
open import Cubical.HITs.Join using (join; inl; inr; push; join-commFun)
open import Cubical.HITs.Susp using (merid)

-- In the self-join, swapping the endpoints reverses the suspension
-- loop and interchanges the two sphere factors in its label.
module Orientation (n : ℕ) where
  private
    d = suc (suc n)
    m = d + d
    to = join→Sphere d d
    back = sphere→Join d d
    J = join (S₊ d) (S₊ d)

    abstract
      graded : (a b : S₊ d) → (b ⌣S a) ≡ -S^ (d · d) (a ⌣S b)
      graded a b = comm⌣S {n = d} {m = d} b a ∙ cong (λ p → subst S₊ p (-S^ (d · d) (a ⌣S b)))
        (isSetℕ m m (+-comm d d) refl) ∙ transportRefl _

      reverse-loop : (u : S₊ m) → sym (σS u) ≡ cong invSphere' (σS u)
      reverse-loop u = rUnit _ ∙ cong (sym (σS u) ∙_) (sym (rCancel (merid (ptSn m))))
        ∙ sym (cong-∙ invSphere' (merid u) (sym (merid (ptSn m))))

  module Even (k : ℕ) (parity : d · d ≡ k + k) where
    private
      untwist : (a b : S₊ d) → (b ⌣S a) ≡ a ⌣S b
      untwist a b = graded a b ∙ cong (λ j → -S^ j (a ⌣S b)) parity ∙ -S^·2 k _

    abstract
      swap : (z : J) → to (join-commFun z) ≡ invSphere' (to z)
      swap (inl a) = refl
      swap (inr b) = refl
      swap (push a b i) j = (cong (λ u → sym (σS u)) (untwist a b) ∙ reverse-loop (a ⌣S b)) j i

      inverse-swap : (x : S₊ (suc m)) → back (invSphere' x) ≡ join-commFun (back x)
      inverse-swap x = cong back (cong invSphere' (sym (Iso.sec (IsoSphereJoin d d) x))
        ∙ sym (swap (back x))) ∙ Iso.ret (IsoSphereJoin d d) (join-commFun (back x))

  module Odd (k : ℕ) (parity : d · d ≡ suc (k + k)) where
    private
      untwist : (a b : S₊ d) → (b ⌣S a) ≡ invSphere (a ⌣S b)
      untwist a b = graded a b ∙ cong (λ j → -S^ j (a ⌣S b)) parity ∙ cong invSphere (-S^·2 k _)

    abstract
      swap : (z : J) → to (join-commFun z) ≡ to z
      swap (inl a) = refl
      swap (inr b) = refl
      swap (push a b i) j = (cong (λ u → sym (σS u)) (untwist a b)
        ∙ cong sym (σ-invSphere (suc n + d) (a ⌣S b))) j i
