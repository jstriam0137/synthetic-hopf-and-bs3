{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenNineTenOrders where

-- Equality in the two kernel estimates detects the order-two
-- part of W₉ on the tenth stem and the whole μ bracket under W₁₀.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; fzero≠fone)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.TorsionTransfer using (two)
open import StemThree.BoundTransfers using (fin-bound)
open import BinaryAscent using (Lower)
open import EighteenBinaryBounds using (A; c)
open import MuProduct using (Nine)
open import NinthStemCandidate using (module Bracket)
import TenthComplete
import TenLetterComparison
import CyclicPrimaryLine as Line
import EighteenNineBound as N
import EighteenTenFibre as F
import EighteenTenLine as L
import EighteenTenBound as B
import EighteenEightAscent
import BinaryFullKernel as Full

module Tenth = Line.With 0 2 5 (TenthComplete.stable 5) refl
P₉ = compGroupHom Tenth.line N.P

module From (low : Lower {A 7} 16 (c 7)) where
  private
    module X = EighteenEightAscent.From low using (nine; ten)
    module K₉ = Full.At (c 9) N.E₉ 7 2 X.nine (N.image B.upper) using (monic)
    module At (h : TenLetterComparison.James) (p : TenLetterComparison.Agreement h) where
      module J = F.On h p using (lift)
      module K₁₀ = Full.At (c 10) F.E₁₀ 15 2 X.ten (B.Given.image h p) using (list)
      abstract
        distinct : (x y : Fin 2) → L.code x ≡ L.code y → x ≡ y
        distinct = K₁₀.list L.code λ r x t q →
          T.rec T.squash₁ (λ { (v , e) → T.map (λ { (i , w) → i , w ∙ e }) (L.cover v) })
            (J.lift L.two r x t q)

  abstract
    nine-mono : isInjective P₉
    nine-mono = K₉.monic P₉ (fin-bound 2) λ r x t q →
      Tenth.At.binary (two 1) (π'-comm 25 {A = S₊∙ 17})
        N.P r x t (N.kernel x q)

    nonzero : ¬ (L.z ≡ 1π' 28)
    nonzero e = T.rec Empty.isProp⊥ (λ { (h , p) →
      fzero≠fone (At.distinct h p fzero fone (sym e)) }) TenLetterComparison.extension

    bracket : (x : fst Nine) → Bracket.Member x → ¬ isInKer L.action x
    bracket x t e = nonzero (L.Line.computes-member x t ∙ e)
