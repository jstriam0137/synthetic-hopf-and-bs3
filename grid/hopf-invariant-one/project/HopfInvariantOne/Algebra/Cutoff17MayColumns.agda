{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.Cutoff17MayColumns where

-- Exhaustive nine-column classification, including the two distinct
-- columns at weight nine in the exceptional degree.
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
  fork0 fork1 fork2 standard pair left3 right3 square mixed : Label

family : Label → Family.Family
family fork0 = Family.fork 0
family fork1 = Family.fork 1
family fork2 = Family.fork 2
family standard = Family.fork 3
family pair = Family.left 2
family left3 = Family.left 3
family right3 = Family.right 3
family square = Family.odd-square
family mixed = Family.mixed₁

weight : Label → ℕ
weight fork0 = 9
weight fork1 = 7
weight fork2 = 5
weight standard = 3
weight pair = 7
weight left3 = 7
weight right3 = 7
weight square = 13
weight mixed = 9

private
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


  too-high : (n : ℕ) → 4 + n < 4 → ⊥
  too-high n h = ¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred h))))

module At (d p : ℕ) (degree : d ≡ Family.At.d 0) where
  private
    module A = Family.At 0
    module O = Order.At d 0 p degree
    module I = Index.InDegree d 0 p degree
    module Wt = Weight.At 0
    module C = Counts.Construction d
    module Box = W.Rectangle d d
    module M = Tri.Construction d p 2
    w = suc p
    reduce : (f : Family.Family) → Wt.Weight w f → Good (A.edges f)
      → Σ[ l ∈ Label ] (A.edges f ≡ A.edges (family l)) × (w ≡ weight l)
    reduce (Family.fork 0) e h = fork0 , refl , N.inj-+m {m = 0} e
    reduce (Family.fork 1) e h = fork1 , refl , N.inj-+m {m = 2} e
    reduce (Family.fork 2) e h = fork2 , refl , N.inj-+m {m = 4} e
    reduce (Family.fork 3) e h = standard , refl , N.inj-+m {m = 6} e
    reduce (Family.fork (suc (suc (suc (suc n))))) e h = Empty.rec (too-high n (h .snd .snd))
    reduce (Family.left 0) e h = Empty.rec (¬-<-zero (h .snd .fst))
    reduce (Family.left 1) e h = Empty.rec (<-irrefl (h .snd .fst))
    reduce (Family.left 2) e h = pair , refl , N.inj-+m {m = 1} e
    reduce (Family.left 3) e h = left3 , refl , N.inj-+m {m = 1} e
    reduce (Family.left (suc (suc (suc (suc n))))) e h = Empty.rec (too-high n (h .snd .snd))
    reduce (Family.right 0) e h = Empty.rec (<-irrefl (h .fst))
    reduce (Family.right 1) e h = fork1 , refl , N.inj-+m {m = 1} e
    reduce (Family.right 2) e h = pair , refl , N.inj-+m {m = 1} e
    reduce (Family.right 3) e h = right3 , refl , N.inj-+m {m = 1} e
    reduce (Family.right (suc (suc (suc (suc n))))) e h = Empty.rec (too-high n (h .snd .snd))
    reduce Family.odd-square e h = square , refl , N.inj-+m {m = 3} e
    reduce Family.mixed₁ e h = mixed , refl , N.inj-+m {m = 7} e
    reduce Family.mixed₂ e h = mixed , refl , N.inj-+m {m = 7} e
    reduce Family.mixed₃ e h = mixed , refl , N.inj-+m {m = 7} e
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
  weighted : (i : I.Index) → suc p ≡ weight (label i)
  weighted i = result i .snd .snd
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
