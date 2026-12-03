{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.AdjacentMayPairSupport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
import Cubical.Data.Nat.Properties as N
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma
open import HopfInvariantOne.Algebra.CubicFrobenius using (twoPower)
import HopfInvariantOne.Algebra.BinaryEdgeEndpoints as Edge
import HopfInvariantOne.Algebra.SparsePairValuations as Pair
import HopfInvariantOne.Algebra.MayAtomicTensorWords as W
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.MayFirstPageTridegrees as Tri
import HopfInvariantOne.Algebra.MayOrderedAtomicClasses as Ordered
import HopfInvariantOne.Algebra.DirectSumEmptyPoint as Support
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC
import HopfInvariantOne.Algebra.MayBigraded as May
import HopfInvariantOne.Algebra.ExteriorWordCounts as Count
import HopfInvariantOne.Algebra.ExteriorTensorBasis as Vec
import HopfInvariantOne.Algebra.TripleEndpointCounts as Endpoints
import HopfInvariantOne.Algebra.SparseThirdFourthTable as Edges
import Cubical.Data.FinData.Base as Fin

-- In Adams filtration two and internal degree 3 · 2^j the only
-- positive May weights on the first page are 2 and 6.
private
  row : (a s k : ℕ) → Edge.end (a , s) ≡ suc k + s → a ≡ k
  row a s k e = N.injSuc (N.inj-+m {l = suc a} {m = s} {n = suc k} e)

  weights : (x y : Edge.Cell) → ℕ
  weights x y = S.mayCost x + (S.mayCost y + 0)

  shaped : (j : ℕ) (x y : Edge.Cell) → Pair.ThreeShape j x y →
    (weights x y ≡ 2) ⊎ (weights x y ≡ 6)
  shaped j (a , s) (b , t) (Pair.neighbours sx ex sy ey) = inl
    (cong₂ (λ c d → weights (c , s) (d , t))
      (row a s 0 (ex ∙ cong suc (sym sx))) (row b t 0 (ey ∙ cong suc (sym sy))))
  shaped j (a , s) (b , t) (Pair.long-square sj ts ex ey) = inr
    (cong₂ (λ c d → weights (c , s) (d , t))
      (row a s 1 (ex ∙ cong suc (sym sj)))
      (row b t 1 (ey ∙ cong suc (sym sj) ∙ cong (2 +_) (sym ts))))

  symmetric : (x y : Edge.Cell) → weights x y ≡ weights y x
  symmetric x y = cong (S.mayCost x +_) (N.+-zero (S.mayCost y))
    ∙ N.+-comm (S.mayCost x) (S.mayCost y) ∙ cong (S.mayCost y +_) (sym (N.+-zero (S.mayCost x)))

  swap-increments : (r : ℕ) (u v : Fin.Fin r) (z : Vec.Index r) →
    Count.increment r u (Count.increment r v z) ≡ Count.increment r v (Count.increment r u z)
  swap-increments (suc r) Fin.zero Fin.zero z = refl
  swap-increments (suc r) Fin.zero (Fin.suc v) z = refl
  swap-increments (suc r) (Fin.suc u) Fin.zero z = refl
  swap-increments (suc r) (Fin.suc u) (Fin.suc v) (a , z) = cong (a ,_) (swap-increments r u v z)

  Ends = (ℕ × ℕ) × (ℕ × ℕ)
  edges : (m k : ℕ) → Ends
  edges m 2 = (suc m , 2 + m) , (2 + m , 3 + m)
  edges m _ = (m , 2 + m) , (m , 2 + m)

  placement : (m : ℕ) (x y : Edge.Cell) → Pair.ThreeShape (suc m) x y →
    (Edges.endpoint x , Edges.endpoint y) ≡ edges m (weights x y)
  placement m (a , s) (b , t) (Pair.neighbours sx ex sy ey) =
    cong₂ _,_ (cong₂ _,_ sx ex) (cong₂ _,_ sy ey) ∙ sym (cong (edges m) w)
    where
    w : weights (a , s) (b , t) ≡ 2
    w = cong₂ (λ c d → weights (c , s) (d , t))
      (row a s 0 (ex ∙ cong suc (sym sx))) (row b t 0 (ey ∙ cong suc (sym sy)))
  placement m (a , s) (b , t) (Pair.long-square sj ts ex ey) =
    cong₂ _,_ (cong₂ _,_ (N.injSuc sj) ex) (cong₂ _,_ (ts ∙ N.injSuc sj) ey)
    ∙ sym (cong (edges m) w)
    where
    w : weights (a , s) (b , t) ≡ 6
    w = cong₂ (λ c d → weights (c , s) (d , t))
      (row a s 1 (ex ∙ cong suc (sym sj)))
      (row b t 1 (ey ∙ cong suc (sym sj) ∙ cong (2 +_) (sym ts)))

word-weights : (j : ℕ) (w : W.Word 2) → S.sumWord 2 S.internalCost w ≡ 3 · twoPower j
  → (S.sumWord 2 S.mayCost w ≡ 2) ⊎ (S.sumWord 2 S.mayCost w ≡ 6)
word-weights j (x , y , tt) e with Pair.three-powers j x y
  (cong (Edge.degree x +_) (sym (N.+-zero (Edge.degree y))) ∙ e)
... | inl shape = shaped j x y shape
... | inr shape with shaped j y x shape
...   | inl w = inl (symmetric x y ∙ w)
...   | inr w = inr (symmetric x y ∙ w)

module At (d j : ℕ) (eq : d ≡ 3 · twoPower j) (p : ℕ) where
  private
    module B = W.Rectangle d d
    module O = Ordered.Construction d p 1 using (canonical)
    module I = Tri.Construction d p 1 using (Index; equivalence)
  alternatives : I.Index → (suc p ≡ 2) ⊎ (suc p ≡ 6)
  alternatives i = subst (λ u → (u ≡ 2) ⊎ (u ≡ 6)) weight
    (word-weights j (B.expand 2 rep) degree)
    where
    c = O.canonical i
    rep = c .fst
    degree = sym (S.At.internal d 2 rep) ∙ c .snd .fst ∙ eq
    weight = sym (S.At.may d 2 rep) ∙ c .snd .snd

  off-weights : (suc p ≡ 2 → ⊥) → (suc p ≡ 6 → ⊥)
    → isContr (May.InDegree.Associated.FirstPagePositive d (suc p) 1 .fst)
  off-weights no₂ no₆ = isOfHLevelRespectEquiv 0 (I.equivalence .fst)
    (Support.Construction.empty-support I.Index AC.Scalars absent)
    where
    absent : I.Index → ⊥
    absent i with alternatives i
    ... | inl w = no₂ w
    ... | inr w = no₆ w

module Unique (d m : ℕ) (eq : d ≡ 3 · twoPower (suc m)) (p : ℕ) where
  private
    r = d · d
    module C = Count.Construction r
    module B = W.Rectangle d d
    module E = Endpoints.Construction d using (edge; edge-unique)
    module I = Tri.Construction d p 1 using (Index; fits-is-prop)
    module O = Ordered.Construction d p 1 using (canonical)
    PairIndices = Fin.Fin r × Fin.Fin r
    counts : PairIndices → Vec.Index r
    counts (a , b) = C.count 2 (a , b , tt)
    ends : PairIndices → Ends
    ends (a , b) = E.edge a , E.edge b
    inj : (a b : PairIndices) → ends a ≡ ends b → a ≡ b
    inj (a , b) (c , e) h = cong₂ _,_ (E.edge-unique a c (cong fst h)) (E.edge-unique b e (cong snd h))

    module OrderedPair (i : I.Index) where
      private
        rep = O.canonical i .fst
        a = rep .fst
        b = rep .snd .fst
        x = B.coordinates a
        y = B.coordinates b
        w : weights x y ≡ suc p
        w = sym (S.At.may d 2 rep) ∙ O.canonical i .snd .snd
        deg : Edge.degree x + Edge.degree y ≡ 3 · twoPower (suc m)
        deg = cong (Edge.degree x +_) (sym (N.+-zero (Edge.degree y)))
            ∙ sym (S.At.internal d 2 rep) ∙ O.canonical i .snd .fst ∙ eq
        counted : counts (a , b) ≡ i .fst
        counted = C.representative 2 (i .fst , i .snd .fst) .snd

      witness : Σ[ v ∈ PairIndices ] ((counts v ≡ i .fst) × (ends v ≡ edges m (suc p)))
      witness with Pair.three-powers (suc m) x y deg
      ... | inl s = (a , b) , counted , placement m x y s ∙ cong (edges m) w
      ... | inr s = (b , a) , (swap-increments r b a (C.count 0 tt) ∙ counted) ,
        placement m y x s ∙ cong (edges m) (symmetric y x ∙ w)

  index-is-prop : isProp I.Index
  index-is-prop i j = Σ≡Prop I.fits-is-prop
    (sym (v .snd .fst) ∙ cong counts (inj (v .fst) (z .fst) (v .snd .snd ∙ sym (z .snd .snd)))
      ∙ z .snd .fst)
    where
    v = OrderedPair.witness i
    z = OrderedPair.witness j
