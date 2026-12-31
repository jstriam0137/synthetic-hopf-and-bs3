{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AdamsExtension where

-- A finite checked stage, with the previous differential retained
-- only through the statement of its presentation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import SteenrodChains
open import SteenrodBasisCoverage
open import AdamsStage
import AdamsAdvance as Proof

Stage : (D b : ℕ) → Profile → Profile → Rows → Type₁
Stage D b A P d = Σ[ X ∈ Pointed₀ ] Σ[ o ∈ Spots P b X ]
  State.Ready P b X o D × State.From.Presented P b X o A d D

module Extend (D b : ℕ) (A P Q : Profile) (d r : Rows) (h k : Matrix)
  (indices : True (Tests.degrees Q D))
  (cycles : Proof.Certificate.Cycles D A P Q d r h k)
  (test : Proof.Certificate.Complete D A P Q d r h k)
  (before : Window (2 + b) D) (here : Window (suc b) D) (after : Window b D)
  (x : Stage D (suc b) A P d) where
  module M = Proof.Advance D A P Q d r h k indices cycles test b before here after
    (fst x) (fst (snd x)) (fst (snd (snd x))) (snd (snd (snd x)))
    using (module B; module At; exists)

  Choice = M.B.Realization
  exists : T.∥ Choice ∥₁
  exists = M.exists

  next : Choice → Stage D b P Q r
  next v = M.B.Y , M.At.L.observations v , M.At.complete v , M.At.L.presented v
