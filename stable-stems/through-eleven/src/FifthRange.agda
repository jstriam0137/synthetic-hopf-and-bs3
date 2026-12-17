{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthRange where

-- Integral comparison through degree seventeen for the odd-dimensional
-- alphabet S⁵. Only the columns 10 and 15 require product calculations.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import SixRestriction using (U; V; module Extend; module Domain)
import SixRestriction as R
import OddJames as O
import SuspensionColumns as Columns

module On (h : U → V) (A : AbGroup ℓ-zero) where
  private
    module C = Columns.For.On (S₊∙ 5) V
      (isConnectedSubtr 3 8 (isConnectedPath 11 (sphereConnected 11) _ _)) h A
    module I = C.Initial 8 (isConnectedσ 4 {A = S₊∙ 5} (sphereConnected 5))
      (isConnectedSubtr 10 1 (isConnectedPath 11 (sphereConnected 11) _ _))
    module N = R.On A
    module D = Domain.On A

    off : (n : ℕ) → isContr (N.H (5 + n)) → isContr (N.H n)
      → isContr (D.H (5 + n)) → isEquiv (C.column (5 + n))
    off n p q = C.vanishing (5 + n) p (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O.On.sphere A 5 n)) q)

    abstract
      first : C.Below 9
      first = I.through , off 4 (N.away 0 8 0 refl) (N.away 0 3 5 refl) (D.away 1 3 0 refl)

      next : isEquiv (C.column 10) → C.Below 14
      next ten = (((((first , ten) ,
        off 6 (N.away 1 0 8 refl) (N.away 0 5 3 refl) (D.away 2 0 3 refl)) ,
        off 7 (N.away 1 1 7 refl) (N.away 0 6 2 refl) (D.away 2 1 2 refl)) ,
        off 8 (N.away 1 2 6 refl) (N.away 0 7 1 refl) (D.away 2 2 1 refl)) ,
        off 9 (N.away 1 3 5 refl) (N.away 0 8 0 refl) (D.away 2 3 0 refl))

  abstract
    embedding : isEquiv (C.column 10) → isEquiv (C.column 15)
      → isEmbedding (Extend.compare A 17 h)
    embedding ten fifteen = C.embedding 17 (((next ten , fifteen) ,
      off 11 (N.away 1 5 3 refl) (N.away 1 0 8 refl) (D.away 3 0 3 refl)) ,
      off 12 (N.away 1 6 2 refl) (N.away 1 1 7 refl) (D.away 3 1 2 refl))
