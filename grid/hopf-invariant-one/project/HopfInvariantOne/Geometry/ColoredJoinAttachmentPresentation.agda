{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinAttachmentPresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.Univalence using (elimIso)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)

module At {ℓ : Level} {A K D : Type ℓ} (attach : K → A) (bd : K → D) where
  record Data (X : Type ℓ) : Type ℓ where
    field
      old : A → X
      cell : D → X
      square : (k : K) → cell (bd k) ≡ old (attach k)
  open Data

  realize : {X : Type ℓ} → Data X → Pushout attach bd → X
  realize d (inl a) = old d a
  realize d (inr x) = cell d x
  realize d (push k i) = square d k (~ i)
  read : {X : Type ℓ} → (Pushout attach bd → X) → Data X
  old (read f) a = f (inl a)
  cell (read f) d = f (inr d)
  square (read f) k i = f (push k (~ i))
  canonical = read (λ x → x)

  -- Elimination is over the named cocone, including its attaching path.
  rectify : ∀ {ℓ'} (Q : (X : Type ℓ) → Data X → Type ℓ')
    → Q (Pushout attach bd) canonical
    → {X : Type ℓ} (d : Data X) → isEquiv (realize d) → Q X d
  rectify Q base d eq = elimIso (λ {X} back forth → Q X (read forth)) base
    (invEq e) (realize d) (retEq e) (secEq e)
    where e = realize d , eq
