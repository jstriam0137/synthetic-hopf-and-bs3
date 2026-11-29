{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.SequentialContraction where

-- The homotopy colimit of inhabited stages with specified null transition
-- maps is contractible. Nullhomotopies need no additional compatibility:
-- their coherent colimit contraction is constructed below.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Sequence.Base
open import Cubical.HITs.SequentialColimit.Base

private
  variable
    ℓ : Level

module ConstantTransitions (X : ℕ → Type ℓ) (point : (n : ℕ) → X n) where

  ConstantSequence : Sequence ℓ
  Sequence.obj ConstantSequence = X
  Sequence.map ConstantSequence {n = n} x = point (suc n)

  private
    center : SeqColim ConstantSequence
    center = incl {n = zero} (point zero)

    thread : (n : ℕ) → center ≡ incl {n = n} (point n)
    thread zero = refl
    thread (suc n) = thread n ∙ push {n = n} (point n)

    stage-path : (n : ℕ) (x : X n) → center ≡ incl {n = n} x
    stage-path n x = thread (suc n) ∙ sym (push {n = n} x)

    cancel-last : ∀ {A : Type ℓ} {a b c : A}
      (p : a ≡ b) (q : b ≡ c) → (p ∙ q) ∙ sym q ≡ p
    cancel-last p q = sym (assoc p q (sym q))
      ∙ cong (p ∙_) (rCancel q) ∙ sym (rUnit p)

    contraction : (z : SeqColim ConstantSequence) → center ≡ z
    contraction (incl {n = n} x) = stage-path n x
    contraction (push {n = n} x i) j =
      hcomp (λ k → λ
        { (i = i0) → stage-path n x j
        ; (i = i1) → cancel-last (thread (suc n))
            (push {n = suc n} (point (suc n))) (~ k) j
        ; (j = i0) → center
        ; (j = i1) → push {n = n} x i })
        (compPath-filler (thread (suc n)) (sym (push {n = n} x)) (~ i) j)

  constant-colimit-contractible : isContr (SeqColim ConstantSequence)
  constant-colimit-contractible = center , contraction

module NullTransitions (X : Sequence ℓ)
  (initial : Sequence.obj X zero)
  (null : (n : ℕ) → Σ[ c ∈ Sequence.obj X (suc n) ]
    ((x : Sequence.obj X n) → c ≡ Sequence.map X x)) where

  private
    point : (n : ℕ) → Sequence.obj X n
    point zero = initial
    point (suc n) = null n .fst

    module C = ConstantTransitions (Sequence.obj X) point

    transition-path : X ≡ C.ConstantSequence
    Sequence.obj (transition-path i) = Sequence.obj X
    Sequence.map (transition-path i) {n = n} x = null n .snd x (~ i)

    transported-contraction : isContr (SeqColim X)
    transported-contraction = subst (λ S → isContr (SeqColim S))
      (sym transition-path) C.constant-colimit-contractible

  null-colimit-contractible : isContr (SeqColim X)
  null-colimit-contractible = incl {n = zero} initial ,
    (λ z → isContr→isContrPath transported-contraction
      (incl {n = zero} initial) z .fst)
