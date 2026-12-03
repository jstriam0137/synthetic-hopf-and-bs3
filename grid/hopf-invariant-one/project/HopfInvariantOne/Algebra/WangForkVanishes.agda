{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangForkVanishes where

-- All ordinary nonminimal fork weights vanish in the genuine May E₂
-- quotient. The initial fork and every interior start have separate
-- explicit probes; the shared weight at start one is handled elsewhere.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Empty as Empty
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.BooleanReflection using (half)
open import HopfInvariantOne.Algebra.MayBinaryWeight using (double-as-add)
open import HopfInvariantOne.Algebra.LucasParity using (half-double)
import HopfInvariantOne.Algebra.WangThirdMayWeights as Weight
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.WangThirdMayIndex as Index
import HopfInvariantOne.Algebra.WangThirdOriginalOrder as Order
import HopfInvariantOne.Algebra.WangSingleColumnVanishes as Single
import HopfInvariantOne.Algebra.WangForkCutRows as Fork
import HopfInvariantOne.Algebra.WangExceptionalCutRows as Cut
import HopfInvariantOne.Algebra.MayEndpointBasisRows as Rows
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.EndpointProbes as P
import HopfInvariantOne.Algebra.EndpointCutRestriction as E

private
  twice : ℕ → ℕ
  twice x = x + x

module OneFork (d r p s : ℕ) (eq : d ≡ Family.At.d r)
  (fork-weight : suc p + twice s ≡ 1 + twice (Family.At.k r))
  (no-left : ¬ (suc p + 1 ≡ twice (Family.At.k r)))
  (no-square : ¬ (suc p + 3 ≡ twice (twice (Family.At.k r))))
  (no-three : ¬ (suc p + 7 ≡ twice (twice (Family.At.k r)))) where
  private
    module A = Family.At r
    module I = Index.InDegree d r p eq
    module W = Weight.At r
    identify : (f : Family.Family) → W.Weight (suc p) f → f ≡ Family.fork s
    identify (Family.fork t) h = cong Family.fork (sym (half-double t)
      ∙ cong half (double-as-add t ∙ N.inj-m+ {m = suc p} (h ∙ sym fork-weight) ∙ sym (double-as-add s)) ∙ half-double s)
    identify (Family.left _) h = Empty.rec (no-left h)
    identify (Family.right _) h = Empty.rec (no-left h)
    identify Family.odd-square h = Empty.rec (no-square h)
    identify Family.mixed₁ h = Empty.rec (no-three h)
    identify Family.mixed₂ h = Empty.rec (no-three h)
    identify Family.mixed₃ h = Empty.rec (no-three h)
  only : (i : I.Index) → I.label i ≡ Family.fork s
  only i = identify (I.label i) (W.Actual.constraint d p eq i)
  unique : isProp I.Index
  unique i j = I.injective i j (only i ∙ sym (only j))

module Interior (d a b : ℕ) (eq : d ≡ Family.At.d (a + b)) where
  private
    r = a + b
    s = 2 + a
    small = 3 + twice b
    p = suc small
    w = suc p
    module A = Family.At r
    k = A.k
    module I = Index.InDegree d r p eq
    module O = Order.At d r p eq
    module F = Fork.Interior a b
    module Row = Rows.Construction d small 2 F.G.project (Fork.probe 2 4)

    fork-weight : w + twice s ≡ 1 + twice k
    fork-weight = solveℕ!
    left-bound : (1 + twice a) + suc (w + 1) ≡ twice k
    left-bound = solveℕ!
    square-bound : (7 + (twice (twice a) + twice b)) + suc (w + 3) ≡ twice (twice k)
    square-bound = solveℕ!
    three-bound : (3 + (twice (twice a) + twice b)) + suc (w + 7) ≡ twice (twice k)
    three-bound = solveℕ!
    module Only = OneFork d r p s eq fork-weight
      (λ h → <-irrefl (subst (suc (w + 1) ≤_) (sym h) (1 + twice a , left-bound)))
      (λ h → <-irrefl (subst (suc (w + 3) ≤_) (sym h) (7 + (twice (twice a) + twice b) , square-bound)))
      (λ h → <-irrefl (subst (suc (w + 7) ≤_) (sym h) (3 + (twice (twice a) + twice b) , three-bound)))
    row : (i : I.Index) → Row.energy i ≡ true
    row i = cong (λ z → P.parity F.read (E.cuts (Cut.asList z)))
      (placement .snd ∙ cong (λ l → R.order (placement .fst) (A.edges l)) (Only.only i)) ∙ F.nonzero (placement .fst)
      where placement = O.ordered i

  open Single.At.WithRow d small F.G.project (Fork.probe 2 4) Only.unique row public using (vanish)

module Initial (d r : ℕ) (eq : d ≡ Family.At.d (suc r)) where
  private
    small = 9 + twice r
    p = suc small
    w = suc p
    module A = Family.At (suc r)
    k = A.k
    module I = Index.InDegree d (suc r) p eq
    module O = Order.At d (suc r) p eq
    module F = Fork.AtZero (3 + r)
    module Row = Rows.Construction d small 2 F.G.project (Fork.probe 0 2)
    fork-weight : w + twice 0 ≡ 1 + twice k
    fork-weight = solveℕ!
    left-bound : 1 + suc (twice k) ≡ w + 1
    left-bound = solveℕ!
    square-bound : (5 + twice r) + suc (w + 3) ≡ twice (twice k)
    square-bound = solveℕ!
    three-bound : (1 + twice r) + suc (w + 7) ≡ twice (twice k)
    three-bound = solveℕ!
    module Only = OneFork d (suc r) p 0 eq fork-weight
      (λ h → <-irrefl (subst (suc (twice k) ≤_) h (1 , left-bound)))
      (λ h → <-irrefl (subst (suc (w + 3) ≤_) (sym h) (5 + twice r , square-bound)))
      (λ h → <-irrefl (subst (suc (w + 7) ≤_) (sym h) (1 + twice r , three-bound)))
    row : (i : I.Index) → Row.energy i ≡ true
    row i = cong (λ z → P.parity F.read (E.cuts (Cut.asList z)))
      (placement .snd ∙ cong (λ l → R.order (placement .fst) (A.edges l)) (Only.only i)) ∙ F.nonzero (placement .fst)
      where placement = O.ordered i

  open Single.At.WithRow d small F.G.project (Fork.probe 0 2) Only.unique row public using (vanish)
