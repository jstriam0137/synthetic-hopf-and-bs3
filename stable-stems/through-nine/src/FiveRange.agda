{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveRange where

-- For S⁴ the unit handles degrees 0 through 6. Above that only the
-- pure class in degree 8 and the mixed class in degree 12 remain.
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
open import FiveRestriction using (U; V; module Extend)
import FiveVanishNine as Nine
import FiveVanish as Five
import OddJames as O
import SuspensionColumns as Columns

module On (h : U → V) (A : AbGroup ℓ-zero) where
  private
    module C = Columns.For.On (S₊∙ 4) V
      (isConnectedSubtr 3 6 (isConnectedPath 9 (sphereConnected 9) _ _)) h A
    module I = C.Initial 6 (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4))
      (isConnectedSubtr 8 1 (isConnectedPath 9 (sphereConnected 9) _ _))
    module N = Nine.On A
    module O₄ = O.On A

    off : (n : ℕ) → isContr (N.H (4 + n)) → isContr (N.H n)
      → isContr S.∥ (U → EM A (4 + n)) ∥₂ → isEquiv (C.column (4 + n))
    off n p q = C.vanishing (4 + n) p (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O₄.sphere 4 n)) q)

    abstract
      first : C.Below 7
      first = I.through , off 3 (N.away 0 6 0 refl) (N.away 0 2 4 refl) (O₄.five 3)

      next : isEquiv (C.column 8) → C.Below 11
      next eight = ((((first , eight) ,
        off 5 (N.away 1 0 6 refl) (N.away 0 4 2 refl) (O₄.five 4)) ,
        off 6 (N.away 1 1 5 refl) (N.away 0 5 1 refl) (Five.On.degree A 2)) ,
        off 7 (N.away 1 2 4 refl) (N.away 0 6 0 refl) (O₄.five 5))

      last : C.Below 11 → isEquiv (C.column 12) → C.Below 15
      last rest twelve = ((((rest , twelve) ,
        off 9 (N.away 1 4 2 refl) (N.away 1 0 6 refl) (O₄.five 6)) ,
        off 10 (N.away 1 5 1 refl) (N.away 1 1 5 refl) (Five.On.degree A 3)) ,
        off 11 (N.away 1 6 0 refl) (N.away 1 2 4 refl) (O₄.five 7))

  abstract
    embedding : isEquiv (C.column 8) → isEquiv (C.column 12)
      → isEmbedding (Extend.compare A 15 h)
    embedding eight twelve = C.embedding 15 (last (next eight) twelve)
