{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimTriangle where

-- Put the entire cofiber diagram in degree 32. Eighteen suspensions
-- suffice for excision at every vertex, regardless of connectivity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Susp using (Susp^'; Susp∙)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import StemSeven.NineRunExcision using (up; c-up; cf-up; quotient)
import CofibrePowers as B

Power = B.Power 31
place = B.along 31
based = B.based 31

P₊ : ℕ → Type₀ → Pointed₀
P₊ k X = Susp∙ (Susp^' (17 + k) X)

module Arrow (k : ℕ) {A Z : Type₀} (i : A → Z) where
  X = P₊ k A
  Y = P₊ k Z
  f : X →∙ Y
  f = up (18 + k) i , refl
  C = P.cofib∙ (fst f)

  abstract
    connected : {W : Type₀} → isConnected 18 (typ (P₊ k W))
    connected {W} = c-up 18 0 (isConnectedZero (Susp^' k W))

    image : isConnectedFun 17 (fst f)
    image = cf-up 17 0 (up (suc k) i) (λ _ → isConnectedZero _)

    cx : isConnected 2 (typ X)
    cx = isConnectedSubtr 2 16 (connected {A})
    cy : isConnected 2 (typ Y)
    cy = isConnectedSubtr 2 16 (connected {Z})
    cc : isConnected 2 (typ C)
    cc = isConnectedCofib 0 {f = fst f} (isConnectedFunSubtr 1 16 _ image)

  module U = B.Cut 31 17 16 refl f (connected {A}) image
  module V = B.Cone 31 17 16 refl f (isConnectedSubtr 17 1 (connected {A})) (connected {Z}) cc

  q : {D : Type₀} → P.cofib i ≃ D → typ C ≃ Susp^' (18 + k) D
  q = quotient (18 + k) i

  abstract
    combine : (m n : ℕ) {D : Type₀} → P.cofib i ≃ D →
      Power m (typ X) → Power n (Susp^' (18 + k) D) → Power (m · n) (typ Y)
    combine m n e u v = based (m · n) {X = Y} cy (U.power m n u (place n (q e) v))

    collapse : (m n : ℕ) → Power m (typ Y) → Power n (typ (P₊ (suc k) A)) →
      Power (m · n) (Susp^' (18 + k) (P.cofib i))
    collapse m n u v = place (m · n) (invEquiv (q (idEquiv _))) (V.quotient m n u v)

    retract : (r : typ Y → typ X) (p : (x : typ X) → r (fst f x) ≡ x) →
      (m : ℕ) → Power m (typ Y) → Power m (Susp^' (18 + k) (P.cofib i))
    retract r p m u = place m (invEquiv (q (idEquiv _))) (V.split r p m u)

    project : (m n : ℕ) → Power m (typ C) → Power n (typ (P₊ (suc k) Z)) →
      Power (m · n) (typ (P₊ (suc k) A))
    project m n u v = place (m · n) (invEquiv (fst V.R.rotation-equivalence))
      (B.Cone.quotient 31 17 16 refl V.R.C.quotient (isConnectedSubtr 17 1 (connected {Z}))
        (isConnectedCofib 16 {f = fst f} image)
        (isConnectedCofib 0 {f = fst V.R.C.quotient} (inrConnected 1 (λ _ → tt) (fst f)
          (isConnected→isConnectedFun 1 (isConnectedSubtr 1 1 cx)))) m n u v)
