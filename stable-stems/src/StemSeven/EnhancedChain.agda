{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EnhancedChain where

-- Rebase each pair along the preceding equivalence. Keep all four
-- extensions of the collapse maps, including those on the middle pairs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import StemSeven.TwoCells
open import StemSeven.CellChain
open import StemSeven.MooreJamesCell using (R)
open import StemSeven.WordBundle using (Rstage; bundle; bottom; read; connected)

import Cubical.HITs.Pushout as P
open import Cubical.HITs.Sn using (S₊)
open import StemSeven.CellCollapse

record Enhanced : Type₀ where
  constructor enhanced
  field
    t : Chain R
  open Chain t public
  field
    r₄ : P.cofib a₄ → S₊ 4
    e₄ : (x : P.cofib a₃) → r₄ (P.inr x) ≡ collapse x
    r₆ : P.cofib a₆ → S₊ 6
    e₆ : (x : P.cofib a₅) → r₆ (P.inr x) ≡ collapse x
    r₈ : P.cofib a₈ → S₊ 8
    e₈ : (x : P.cofib a₇) → r₈ (P.inr x) ≡ collapse x

private
  step : (n : ℕ) {X : Type₀} → X ≃ Rstage n →
    T.∥ Two (n + n) X (Rstage (suc n)) ∥₁
  step n e = subst (λ Y → T.∥ Two (n + n) Y (Rstage (suc n)) ∥₁)
    (sym (ua e)) (bundle n)

abstract
  stages : T.∥ Enhanced ∥₁
  stages =
    T.rec T.squash₁ (λ { (a3 , a4 , e2 , r4 , p4) →
    T.rec T.squash₁ (λ { (a5 , a6 , e3 , r6 , p6) →
    T.rec T.squash₁ (λ { (a7 , a8 , e4 , r8 , p8) →
    T.map (λ { (a9 , a10 , e5 , r , p) →
      enhanced (chain a3 a4 a5 a6 a7 a8 a9 a10 r p (read ∘ fst e5)
        (isConnectedComp read (fst e5) 12 connected (isEquiv→isConnected _ (snd e5) 12))) r4 p4 r6 p6 r8 p8
      }) (step 4 e4) }) (step 3 e3) }) (step 2 e2) }) (step 1 bottom)
