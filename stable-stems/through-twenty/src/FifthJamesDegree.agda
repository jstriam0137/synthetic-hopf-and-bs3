{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthJamesDegree where

-- The sixth column extends the mod-two comparison by one degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Data.Nat using (ℕ; suc; _^_; _+_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre; down)
open import FiveFibre using (James; Agreement)
import FiveFibreCore
open import Cubical.Homotopy.Group.LES using (module π'LES)
import FiveRestriction as R
import FiveColumns
import JamesSixteen
import JamesTwentiethColumn
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import FiveRestriction using (U; V; module Extend)
import FiveVanishNine as Nine
import FiveVanish as Five
import OddJames as O
import SuspensionColumns as Columns

module Through (h : U → V) (A : AbGroup ℓ-zero) where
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

  private
    columns : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
      → isEquiv (C.column 20) → C.Below 20
    columns eight twelve sixteen twenty = (((((last (next eight) twelve , sixteen) ,
      off 13 (N.away 2 0 6 refl) (N.away 1 4 2 refl) (O₄.five 8)) ,
      off 14 (N.away 2 1 5 refl) (N.away 1 5 1 refl) (Five.On.degree A 4)) ,
      off 15 (N.away 2 2 4 refl) (N.away 1 6 0 refl) (O₄.five 9)) , twenty)

  abstract
    through : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
      → isEquiv (C.column 20) → C.Below 23
    through a b c d = (((columns a b c d ,
      off 17 (N.away 2 4 2 refl) (N.away 2 0 6 refl) (O₄.five 10)) ,
      off 18 (N.away 2 5 1 refl) (N.away 2 1 5 refl) (Five.On.degree A 5)) ,
      off 19 (N.away 2 6 0 refl) (N.away 2 2 4 refl) (O₄.five 11))

    embedding : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
      → isEquiv (C.column 20) → isEmbedding (Extend.compare A 20 h)
    embedding a b c d = C.embedding 20 (columns a b c d)

    higher : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
      → isEquiv (C.column 20) → isEmbedding (Extend.compare A 23 h)
    higher a b c d = C.embedding 23 (through a b c d)

    sixth : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
      → isEquiv (C.column 20) → isEquiv (C.column 24) → isEmbedding (Extend.compare A 24 h)
    sixth a b c d e = C.embedding 24 (through a b c d , e)

import JamesSixthColumn
import BinaryJamesRange

module On (h : James) (p : Agreement h) where
  module F = π'LES h
  module I₀ = FiveFibre.On h p
  module G = π'LES I₀.j

  abstract
    high : Mod 2 G.fib 22
    high Z two = fibre (fst I₀.j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 22
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst I₀.j) (λ _ → refl) Z 23
        (Through.sixth (fst h) Z (FiveColumns.On.eight h p Z two)
          (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)
          (JamesTwentiethColumn.On.twenty h p Z two)
          (JamesSixthColumn.On.twenty-four h p Z two)))) (pt F.fib)

  module Range = BinaryJamesRange.At (S₊∙ 4) (S₊∙ 8) h I₀.j (λ _ → refl) 19
    (isConnectedSubtr 4 3 I₀.connected) high
