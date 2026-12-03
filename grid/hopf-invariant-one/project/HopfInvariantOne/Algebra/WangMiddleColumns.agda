{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.WangMiddleColumns where

-- Coordinates in the shared weight 2k−1. The degenerate right path
-- through 1 is the fork; the left and right paths through 2 coincide.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Empty as Empty
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Algebra.BooleanReflection using (half)
open import HopfInvariantOne.Algebra.MayBinaryWeight using (double-as-add)
open import HopfInvariantOne.Algebra.LucasParity using (half-double)
import HopfInvariantOne.Algebra.WangThirdMayWeights as Weight
import HopfInvariantOne.Algebra.WangThirdMayFamilies as Family
import HopfInvariantOne.Algebra.WangThirdMayIndex as Index
import HopfInvariantOne.Algebra.WangThirdOriginalOrder as Order
import HopfInvariantOne.Algebra.SparseEdgeResidues as R
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.TripleEndpointCounts as Counts
import HopfInvariantOne.Algebra.ExteriorWordCounts as Count
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.BinaryEdgeEndpoints as Edge

data Label : Type₀ where
  fork pair : Label
  left right : ℕ → Label

family : Label → Family.Family
family fork = Family.fork 1
family pair = Family.left 2
family (left n) = Family.left (3 + n)
family (right n) = Family.right (3 + n)

private
  twice = λ (x : ℕ) → x + x
  Pattern = R.Triple (ℕ × ℕ)
  adv : ℕ × ℕ → Type₀
  adv (a , b) = a < b
  Good : Pattern → Type₀
  Good (a , b , c) = adv a × adv b × adv c
  unsort : (o : R.Order) (v : Pattern) → Good (R.order o v) → Good v
  unsort R.abc v (x , y , z) = x , y , z
  unsort R.acb v (x , z , y) = x , y , z
  unsort R.bac v (y , x , z) = x , y , z
  unsort R.bca v (y , z , x) = x , y , z
  unsort R.cab v (z , x , y) = x , y , z
  unsort R.cba v (z , y , x) = x , y , z

module At (d r : ℕ) (degree : d ≡ Family.At.d (suc r)) where
  p = 8 + twice r
  w = suc p
  private
    module A = Family.At (suc r)
    module O = Order.At d (suc r) p degree
    module I = Index.InDegree d (suc r) p degree
    module Wt = Weight.At (suc r)
    module C = Counts.Construction d
    module Box = W.Rectangle d d
    module M = Tri.Construction d p 2
    module Rep = Ordered.Construction d p 2
    k = 5 + r
    only-fork : (s : ℕ) → Wt.Weight w (Family.fork s) → s ≡ 1
    only-fork s e = sym (half-double s) ∙ cong half (double-as-add s ∙ N.inj-m+ {m = w} (e ∙ target)) ∙ half-double 1
      where
      target : 1 + twice k ≡ w + twice 1
      target = solveℕ!
    no-square : Wt.Weight w Family.odd-square → ⊥
    no-square e = <-irrefl (subst (suc (w + 3) ≤_) (sym e) (7 + twice r , gap))
      where
      gap : (7 + twice r) + suc (w + 3) ≡ twice (twice k)
      gap = solveℕ!
    no-mixed : Wt.Weight w Family.mixed₁ → ⊥
    no-mixed e = <-irrefl (subst (suc (w + 7) ≤_) (sym e) (3 + twice r , gap))
      where
      gap : (3 + twice r) + suc (w + 7) ≡ twice (twice k)
      gap = solveℕ!

  Valid : Label → Type₀
  Valid (left n) = (3 + n) < k
  Valid (right n) = (3 + n) < k
  Valid fork = 1 < k
  Valid pair = 2 < k

  private
    reduce : (f : Family.Family) → Wt.Weight w f → Good (A.edges f)
      → Σ[ l ∈ Label ] (A.edges f ≡ A.edges (family l)) × Valid l
    reduce (Family.fork s) wgt advs = fork , cong (λ t → A.edges (Family.fork t)) e , subst (_< k) e (advs .snd .snd)
      where e = only-fork s wgt
    reduce (Family.left zero) _ h = Empty.rec (¬-<-zero (h .snd .fst))
    reduce (Family.left 1) _ h = Empty.rec (<-irrefl (h .snd .fst))
    reduce (Family.left 2) _ h = pair , refl , h .snd .snd
    reduce (Family.left (suc (suc (suc n)))) _ h = left n , refl , h .snd .snd
    reduce (Family.right zero) _ h = Empty.rec (<-irrefl (h .fst))
    reduce (Family.right 1) _ h = fork , refl , h .snd .snd
    reduce (Family.right 2) _ h = pair , refl , h .snd .snd
    reduce (Family.right (suc (suc (suc n)))) _ h = right n , refl , h .snd .snd
    reduce Family.odd-square wgt _ = Empty.rec (no-square wgt)
    reduce Family.mixed₁ wgt _ = Empty.rec (no-mixed wgt)
    reduce Family.mixed₂ wgt _ = Empty.rec (no-mixed wgt)
    reduce Family.mixed₃ wgt _ = Empty.rec (no-mixed wgt)
    good : (i : I.Index) → Good (A.edges (I.label i))
    good i = unsort (z .fst) _ (subst Good (z .snd)
      (Edge.advances (Box.coordinates (v .fst)) , Edge.advances (Box.coordinates (v .snd .fst)) ,
       Edge.advances (Box.coordinates (v .snd .snd))))
      where
      z = O.ordered i
      v = O.word i
    result = λ (i : I.Index) → reduce (I.label i) (Wt.Actual.constraint d p degree i) (good i)

  label : I.Index → Label
  label i = result i .fst
  valid : (i : I.Index) → Valid (label i)
  valid i = result i .snd .snd
  ordered : (i : I.Index) → Σ[ o ∈ R.Order ] T.map₃ C.edge (O.word i) ≡ R.order o (A.edges (family (label i)))
  ordered i = z .fst , z .snd ∙ cong (R.order (z .fst)) (result i .snd .fst)
    where z = O.ordered i
  injective : (i j : I.Index) → label i ≡ label j → i ≡ j
  injective i j path = Σ≡Prop M.fits-is-prop
    (sym (rep i) ∙ C.same-count (O.word i) (O.word j) (ordered i .fst) (ordered j .fst) (A.edges (family (label j)))
      (ordered i .snd ∙ cong (λ c → R.order (ordered i .fst) (A.edges (family c))) path) (ordered j .snd) ∙ rep j)
    where
    rep : (h : I.Index) → C.count (O.word h) ≡ h .fst
    rep h = Count.Construction.representative (d · d) 3 (h .fst , h .snd .fst) .snd
