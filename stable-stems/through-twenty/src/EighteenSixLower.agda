{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenSixLower where

-- Use equality in the quotient by ker E₅ to count its image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Algebra.Group.Morphisms
open import StemThree.FiniteFamilyBound using (source-bound; isPropBound)
open import StemThree.BoundTransfers using (fin-bound)
open import SixHopfParity using (module L)
open import BinaryBounds using (Upper; module Along)
open import EighteenSixExact using (A₅; A₆; c₅; c₆; E₅; H; module On)
open import EighteenFifthExact using (Z)
open import EighteenFifthImage using (module OnSix; family)
open import FourteenOctonionKernel using (σ²₉)
open import FourteenSevenEleven using (marked-eleven)
open import TenBinaryChart using (σ²₁₁; module Q)
open import EighteenFifthSquare using (kills)
import SixJames
open IsGroupHom

open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import OddSphereFiniteness using (module Odd)
open import BinaryAscent using (Lower; through)
import EighteenFifthBound
import BinaryKernelBound
import FiniteKernelComparison

module K = BinaryKernelBound.At c₅ E₅ using (BoundAt; bound)

module At (h : SixJames.James) (p : SixJames.Agreement h) (m : Q.Mark Z σ²₁₁) where
  private
    module A = EighteenFifthBound.At h p using (module D; module With; module X)
    module B = A.With m using (module V; kernel)

  abstract
    zero : (i : Fin 2) → isInKer E₅ (fst B.V.rest i)
    zero i = A.X.square (fst B.V.rest i) ∙ cong (Iso.fun A.X.adj)
      (A.D.killed (fst (fst (fst m)) (fzero , i))) ∙ pres1 (snd (L.Source.up 22))

    small : K.BoundAt 2
    small = K.bound 2 (fst B.V.rest) (λ r x t → B.kernel x) (source-bound (fst B.V.rest) (fin-bound 2))

  module C = FiniteKernelComparison.Along B.V.rest E₅ zero B.kernel 2 (idEquiv _)
    (isFinSet→Discrete (Odd.finite 1 17)) using (compare)

  abstract
    ascent : Lower {A₅} 32 c₅ → Lower {A₆} 32 c₆
    ascent a = through c₅ c₆ E₅ (H h) (On.annihilate h p) 2 16 2 small
      (λ _ x y → C.compare (fst x) (fst y)) a family (OnSix.reach h p)

abstract
  ascent : Lower {A₅} 32 c₅ → Lower {A₆} 32 c₆
  ascent a = T.rec2 T.squash₁ (λ { (h , p) m → At.ascent h p m a })
    SixJames.extension marked-eleven
