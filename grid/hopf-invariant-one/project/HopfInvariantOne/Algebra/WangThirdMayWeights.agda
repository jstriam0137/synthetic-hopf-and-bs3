{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangThirdMayWeights where

-- Exact weight constraints on every basis vector of the Wang third
-- line. The mixed families have one common weight, independent of
-- the intermediate endpoint; the two exceptional weights are fixed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as O
import HopfInvariantOne.Algebra.SparseThirdFourthTable as Table
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.TripleEndpointCounts as Counts
import HopfInvariantOne.Algebra.WangMinimalMayWords as Words
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.WangThirdMayIndex as Index

private
  twice : ℕ → ℕ
  twice x = x + x
  Pattern = R.Triple (ℕ × ℕ)
  total : (ℕ × ℕ → ℕ) → Pattern → ℕ
  total f (a , b , c) = f a + (f b + f c)
  equation : ℕ → Pattern → Type₀
  equation w v = (w + 3) + twice (total fst v) ≡ twice (total snd v)

  cell-equation : (v : R.Triple W.Cell) → equation (S.sumWord 3 S.mayCost (Words.word v)) (Table.map₃ Table.endpoint v)
  cell-equation ((a , u) , (b , v) , (c , z)) = calc a b c u v z
    where
    calc : (a b c u v z : ℕ) → ((suc (a + a) · 1 + (suc (b + b) · 1 + (suc (c + c) · 1 + 0))) + 3)
      + twice (u + (v + z)) ≡ twice ((suc a + u) + ((suc b + v) + (suc c + z)))
    calc a b c u v z = solveℕ!

  reorder : (o : R.Order) (a b c : ℕ) → let x , y , z = R.order o (a , b , c) in x + (y + z) ≡ a + (b + c)
  reorder R.abc a b c = refl
  reorder R.acb a b c = solveℕ!
  reorder R.bac a b c = solveℕ!
  reorder R.bca a b c = solveℕ!
  reorder R.cab a b c = solveℕ!
  reorder R.cba a b c = solveℕ!

  total-order : (o : R.Order) (f : ℕ × ℕ → ℕ) (v : Pattern) → total f (R.order o v) ≡ total f v
  total-order o f (a , b , c) = cong (λ x → x .fst + (x .snd .fst + x .snd .snd))
    (Table.map-order f o (a , b , c)) ∙ reorder o (f a) (f b) (f c)

  invariant : (w : ℕ) (o : R.Order) (v : Pattern) → equation w (R.order o v) ≡ equation w v
  invariant w o v i = ((w + 3) + twice (total-order o fst v i)) ≡ twice (total-order o snd v i)

  move-left : (w s : ℕ) → (3 + twice s) + (w + twice s) ≡ (w + 3) + twice (s + s)
  move-left w s = solveℕ!
  move-right : (k s : ℕ) → twice (1 + (suc s + k)) ≡ (3 + twice s) + (1 + twice k)
  move-right k s = solveℕ!
  mixed-left : (w s : ℕ) → (4 + twice s) + (w + 1) ≡ (w + 3) + twice (1 + s)
  mixed-left w s = solveℕ!
  mixed-right : (s k : ℕ) → twice (2 + (s + k)) ≡ (4 + twice s) + twice k
  mixed-right s k = solveℕ!
  mixed-right' : (s k : ℕ) → twice (s + (2 + k)) ≡ (4 + twice s) + twice k
  mixed-right' s k = solveℕ!

module At (r : ℕ) where
  private module A = Family.At r
  Weight : ℕ → Family.Family → Type₀
  Weight w (Family.fork s) = w + twice s ≡ 1 + twice A.k
  Weight w (Family.left s) = w + 1 ≡ twice A.k
  Weight w (Family.right s) = w + 1 ≡ twice A.k
  Weight w Family.odd-square = w + 3 ≡ twice (twice A.k)
  Weight w Family.mixed₁ = w + 7 ≡ twice (twice A.k)
  Weight w Family.mixed₂ = w + 7 ≡ twice (twice A.k)
  Weight w Family.mixed₃ = w + 7 ≡ twice (twice A.k)

  private
    finish : (w : ℕ) (f : Family.Family) → equation w (A.edges f) → Weight w f
    finish w (Family.fork s) h = N.inj-m+ {m = 3 + twice s} (move-left w s ∙ h ∙ move-right A.k s)
    finish w (Family.left s) h = N.inj-m+ {m = 4 + twice s} (mixed-left w s ∙ h ∙ mixed-right s A.k)
    finish w (Family.right s) h = N.inj-m+ {m = 4 + twice s} (mixed-left w s ∙ h ∙ mixed-right' s A.k)
    finish w Family.odd-square h = sym (N.+-zero (w + 3)) ∙ h ∙ rhs A.prev
      where
      rhs : (x : ℕ) → twice (2 + (x + x)) ≡ twice (twice (suc x))
      rhs x = solveℕ!
    finish w Family.mixed₁ h = N.inj-m+ {m = 2} (lhs w ∙ h ∙ rhs A.prev)
      where
      lhs : (x : ℕ) → 2 + (x + 7) ≡ (x + 3) + 6
      lhs x = solveℕ!
      rhs : (x : ℕ) → twice (3 + (x + x)) ≡ 2 + twice (twice (suc x))
      rhs x = solveℕ!
    finish w Family.mixed₂ h = N.inj-m+ {m = 2} (lhs w ∙ h ∙ rhs A.prev)
      where
      lhs : (x : ℕ) → 2 + (x + 7) ≡ (x + 3) + 6
      lhs x = solveℕ!
      rhs : (x : ℕ) → twice (x + (3 + x)) ≡ 2 + twice (twice (suc x))
      rhs x = solveℕ!
    finish w Family.mixed₃ h = N.inj-m+ {m = 2} (lhs w ∙ h ∙ rhs A.prev)
      where
      lhs : (x : ℕ) → 2 + (x + 7) ≡ (x + 3) + 6
      lhs x = solveℕ!
      rhs : (x : ℕ) → twice (x + (x + 3)) ≡ 2 + twice (twice (suc x))
      rhs x = solveℕ!

  module Actual (d p : ℕ) (eq : d ≡ A.d) where
    private
      module I = Index.InDegree d r p eq
      module B = W.Rectangle d d
      module C = Counts.Construction d
    constraint : (i : I.Index) → Weight (suc p) (I.label i)
    constraint i = finish (suc p) (I.label i) (transport (invariant (suc p) (I.permutation i) (A.edges (I.label i)))
      (subst (equation (suc p)) (sym (Table.map-order C.edge (I.order i) local) ∙ I.placement i) sorted))
      where
      c = O.Construction.canonical d p 2 i
      local = c .fst .fst , c .fst .snd .fst , c .fst .snd .snd .fst
      edge = Table.map₃ C.edge local
      cells = Table.map₃ B.coordinates local
      raw = subst (λ w → equation w edge) (sym (S.At.may d 3 (c .fst)) ∙ c .snd .snd) (cell-equation cells)
      sorted = transport (sym (invariant (suc p) (I.order i) edge)) raw
