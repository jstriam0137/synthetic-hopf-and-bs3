{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthJamesHalves where

-- Halving in the kernel of the bottom inclusion S⁴ → fib(H₂) in degree eighteen.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre; down)
open import FiveFibre using (James; Agreement)
open import Cubical.Data.Sigma using (_×_)

import FiveFibreCore
open import Cubical.Homotopy.Group.LES using (module π'LES)
import FiveRestriction as R
import FiveColumns
import JamesSixteen
import JamesTwentiethColumn
import NineJamesDetection as Detection
open IsGroupHom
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
    embedding : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
      → isEquiv (C.column 20) → isEmbedding (Extend.compare A 20 h)
    embedding a b c d = C.embedding 20 (columns a b c d)

    higher : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
      → isEquiv (C.column 20) → isEmbedding (Extend.compare A 23 h)
    higher a b c d = C.embedding 23 (((columns a b c d ,
      off 17 (N.away 2 4 2 refl) (N.away 2 0 6 refl) (O₄.five 10)) ,
      off 18 (N.away 2 5 1 refl) (N.away 2 1 5 refl) (Five.On.degree A 5)) ,
      off 19 (N.away 2 6 0 refl) (N.away 2 2 4 refl) (O₄.five 11))

module On (h : James) (p : Agreement h) where
  module F = π'LES h
  module I₀ = FiveFibre.On h p
  module G = π'LES I₀.j
  X = π'Gr 17 (S₊∙ 4)
  include = G.A→B 17
  abstract
    high : Mod 2 G.fib 21
    high Z two = fibre (fst I₀.j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 21
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst I₀.j) (λ _ → refl) Z 22
          (Through.higher (fst h) Z (FiveColumns.On.eight h p Z two)
            (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)
            (JamesTwentiethColumn.On.twenty h p Z two)))) (pt F.fib)

  private
    acyclic : Mod 2 G.fib 18
    acyclic Z two = down Z 18 (down Z 19 (down Z 20 (high Z two)))

  abstract
    divide : (x : fst X) → isInKer include x →
      T.∥ Σ[ y ∈ fst X ] isInKer include y × (pos 2 ℤ[ X ]· y ≡ x) ∥₁
    divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , w) → fst (G.fib→A 17) u , G.Im-fib→A⊂Ker-A→B 17 _ T.∣ u , refl ∣₁ ,
        sym (homPresℤ· (G.fib→A 17) u (pos 2)) ∙ cong (fst (G.fib→A 17)) w ∙ t })
        (Detection.For.halves G.fib (isConnectedSubtr 4 3 I₀.connected) 15 acyclic v) })
        (G.Ker-A→B⊂Im-fib→A 17 x r)
