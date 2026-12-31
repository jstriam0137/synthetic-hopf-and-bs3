{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module TwentySeventhTransfer where

-- At the prime two, at most 32 labels are lost under E₆. In the next
-- group one new bit is forced by the preceding suspension kernel.
-- The two estimates work in both directions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (compEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin using (Fin; factorEquiv; fzero; fone)
open import Cubical.Relation.Nullary using (Discrete)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.FiniteFamilyBound using (source-bound; isPropBound)
open import StemThree.BoundTransfers using (group-extension; fin-bound)
open import ChosenCharts using (C; _⊕_)
open import PeriodCharts using (period; along; both)
open import PrimaryVanishing using (Free)
open import ThreeByThree using (send)
open import LoopDetection using (Mod)
open import LoopHopf using (module Between)
open import RelativeMultiple using (Killed)
open import BinaryAscent using (Lower; advance)
open import BinaryBounds using (Upper; Image; module Along)
open import KernelLabels using (Reach; restricted)
open import FiniteKernelLift using (Family)
import BinaryKernelBound
import BinaryJamesFamilies
import BinaryShortQuotient

A₆ = π'Gr 25 (S₊∙ 6)
A₇ = π'Gr 26 (S₊∙ 7)
c₆ = π'-comm 24 {A = S₊∙ 6}
c₇ = π'-comm 25 {A = S₊∙ 7}
E₆ = suspMapπ'Hom {A = S₊∙ 6} 25
Y = π'Gr 26 (S₊∙ 13)
Z = π'Gr 27 (S₊∙ 13)
module L = Between (S₊∙ 6) (S₊∙ 12)
module Kernel = BinaryKernelBound.At c₆ E₆
module Previous = BinaryKernelBound.At (π'-comm 23 {A = S₊∙ 6}) (suspMapπ'Hom {A = S₊∙ 6} 24)
  using (BoundAt)

Odd = C 3 ⊕ C 5
Large = (C 32 ⊕ C 2) ⊕ Odd
Small = C 16 ⊕ C 2
short : fst Large
short = (fzero , fone) , fzero , fzero
Finite : Group₀ → Type₀
Finite G = T.∥ Σ[ b ∈ ℕ ] Killed (suc b) G ∥₁

private
  abstract
    free : Free 2 Odd
    free x t = sym (snd (inverse 15 2 8 1 refl) Odd x
      (both {C 3} {C 5} 15 (period 2 5) (period 4 3) x))
      ∙ cong (pos 8 ℤ[ Odd ]·_) t ∙ rUnitℤ· Odd _

module At (h : L.James) (j : S₊∙ 6 →∙ π'LES.fib h)
  (tri : (x : typ (S₊∙ 6)) → fst (fst j x) ≡ fst L.σ x)
  (c : isConnected 4 (typ (π'LES.fib j)))
  (low : Mod 2 (π'LES.fib j) 25) (high : Mod 2 (π'LES.fib j) 26) where
  module A = BinaryJamesFamilies.At (S₊∙ 6) (S₊∙ 12) h j tri 22 c low
  module B = BinaryJamesFamilies.At (S₊∙ 6) (S₊∙ 12) h j tri 23 c high
  H = A.H

  module AtShort (e : GroupEquiv Large Z) (hit : isInIm B.H (fst (fst e) short)) where
    private
      abstract
        off : isInKer B.d (fst (fst e) short)
        off = T.rec (GroupStr.is-set (snd (π'Gr 25 (π'LES.fib h))) _ _) (λ { (v , t) →
          cong (fst B.d) (sym t) ∙ B.vanishes v }) hit
      module Q = BinaryShortQuotient.At {C 32} {Odd} (π'-comm 26 {A = S₊∙ 13}) e B.d free off
        using (cover; line)

    abstract
      kernel : Finite A₆ → Finite Z → Kernel.BoundAt 32
      kernel six z = Kernel.compare B.i (B.J.Count.monic six) 32 Q.line
        (λ r x t k → Q.cover z r _ (send {n = 2 ^ r} B.i x t) (B.J.previous x k))
        (source-bound Q.line (fin-bound 32))

  module From (e : GroupEquiv Small Y) (bound : Previous.BoundAt 16) (finite : Finite A₇) where
    private
      module F = A.From 15 1 3 bound (along 16 e
        (both {C 16} {C 2} 16 (period 15 1) (period 1 8))) using (family)

    abstract
      family : T.∥ Σ[ a ∈ Family 2 (fst Y) ] ((i : Fin 2) → Reach H (fst a i)) ∥₁
      family = F.family (compEquiv (invEquiv (factorEquiv {16} {2})) (fst e)) finite

    module Given (k : Kernel.BoundAt 32) where
      abstract
        six : Upper {A₇} 8 c₇ → Upper {A₆} 128 c₆
        six b r = T.rec (isPropBound _ _) (λ { (v , t) →
          group-extension {m = 4} {n = 32} (restricted c₆ E₆ r)
            (Along.factor c₆ c₇ E₆ H B.J.U.annihilate 1 4 b v t r) (k r) }) family

        seven : Discrete (fst A₇) → Lower {A₆} 128 c₆ → Lower {A₇} 8 c₇
        seven d a = T.rec T.squash₁ (λ { (v , t) →
          advance c₆ c₇ E₆ H B.J.U.annihilate 32 4 2 k d a v t }) family
