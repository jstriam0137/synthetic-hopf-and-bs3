{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesChain where

-- Rebase each pair along the preceding equivalence. Only the last
-- pair needs the map extending collapse. All chart choices stay truncated.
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

private
  step : (n : ℕ) {X : Type₀} → X ≃ Rstage n →
    T.∥ Two (n + n) X (Rstage (suc n)) ∥₁
  step n e = subst (λ Y → T.∥ Two (n + n) Y (Rstage (suc n)) ∥₁)
    (sym (ua e)) (bundle n)

abstract
  stages : T.∥ Chain R ∥₁
  stages =
    T.rec T.squash₁ (λ { (a3 , a4 , e2 , _) →
    T.rec T.squash₁ (λ { (a5 , a6 , e3 , _) →
    T.rec T.squash₁ (λ { (a7 , a8 , e4 , _) →
    T.map (λ { (a9 , a10 , e5 , r , p) →
      chain a3 a4 a5 a6 a7 a8 a9 a10 r p (read ∘ fst e5)
        (isConnectedComp read (fst e5) 12 connected (isEquiv→isConnected _ (snd e5) 12))
      }) (step 4 e4) }) (step 3 e3) }) (step 2 e2) }) (step 1 bottom)
